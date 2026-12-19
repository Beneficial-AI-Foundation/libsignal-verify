import VersoManual
import VersoBlueprint.PreviewManifest
import LibsignalVerifyBlueprint.Blueprint
open Verso Doc
open Verso.Genre Manual

private def graphLayoutCss : String := r#"
.bp_graph_fullwidth .bp_graph_canvas {
  margin-top: 0.55rem;
  border: 1px solid var(--bp-color-border, #cbd5e1);
  border-radius: 0.6rem;
  background: var(--bp-color-surface, #ffffff);
  cursor: grab;
}
.bp_graph_fullwidth .bp_graph_canvas:active {
  cursor: grabbing;
}
.bp_graph_nav_tools {
  display: inline-flex;
  align-items: center;
  flex-wrap: wrap;
  gap: 0.35rem;
}
.bp_graph_find_input {
  width: clamp(10rem, 18vw, 15rem);
  min-width: 8rem;
  border: 1px solid var(--bp-color-border, #cbd5e1);
  border-radius: var(--bp-radius-md, 0.45rem);
  background: var(--bp-color-surface, #ffffff);
  color: var(--bp-color-text-strong, #0f172a);
  padding: 0.34rem 0.55rem;
  font-size: 0.82rem;
  line-height: 1.2;
}
.bp_graph_find_input:focus-visible {
  outline: 2px solid var(--bp-color-accent, #0f766e);
  outline-offset: 2px;
}
.bp_graph_nav_btn {
  min-width: 2rem;
  padding: 0.36rem 0.58rem;
}
.bp_graph_fallback {
  margin: 1rem;
  padding: 0.75rem 1rem;
  border: 1px solid var(--bp-color-border, #cbd5e1);
  border-radius: 0.5rem;
  background: var(--bp-color-surface-muted, #f8fafc);
  color: var(--bp-color-text-muted, #334155);
  font-size: 0.92rem;
  line-height: 1.5;
}
.bp_graph_fallback a {
  color: var(--bp-color-link, #1d4ed8);
  font-weight: 600;
}
.bp_graph_node_highlight polygon,
.bp_graph_node_highlight ellipse,
.bp_graph_node_highlight path {
  stroke: #b45309 !important;
  stroke-width: 3.5px !important;
}
.bp_graph_fullwidth.bp_graph_expanded {
  position: fixed;
  inset: 0.75rem;
  z-index: 1200;
  width: auto !important;
  margin: 0;
  padding: 0.75rem 0.9rem 0.85rem;
  background: var(--bp-color-surface, #ffffff);
  border: 1px solid var(--bp-color-border, #cbd5e1);
  border-radius: 0.75rem;
  box-shadow: 0 20px 50px rgba(15, 23, 42, 0.22);
  display: flex;
  flex-direction: column;
}
.bp_graph_fullwidth.bp_graph_expanded .bp_graph_controls {
  margin-top: 0;
}
.bp_graph_fullwidth.bp_graph_expanded .bp_graph_canvas {
  flex: 1 1 auto;
  height: auto !important;
  max-height: none !important;
  min-height: 0 !important;
  resize: none;
}
"#

private def graphLayoutJs : String := r#"
(function () {
  const TARGET_LABEL_PX = 12.5;

  function parseViewBox(svg) {
    const raw = (svg.getAttribute("viewBox") || "").trim().split(/[\s,]+/).map(Number);
    if (raw.length === 4 && raw.every(Number.isFinite) && raw[2] > 0 && raw[3] > 0) {
      return { x: raw[0], y: raw[1], w: raw[2], h: raw[3] };
    }
    return null;
  }

  function getZoomHandles(block) {
    const controller = block.__bpGraphController;
    const gv = controller && controller.state && controller.state.graphviz;
    if (!gv || typeof gv.zoomSelection !== "function" || typeof gv.zoomBehavior !== "function") {
      return null;
    }
    const sel = gv.zoomSelection();
    const behavior = gv.zoomBehavior();
    if (!sel || sel.empty() || !behavior) return null;
    return { gv, sel, behavior };
  }

  function nodeLabel(node) {
    const texts = Array.from(node.querySelectorAll("text"))
      .map(function (t) { return (t.textContent || "").trim(); })
      .filter(Boolean);
    return texts.join(" ").trim() || (node.getAttribute("id") || "");
  }

  function readNodeFontUnits(svg, targetNode) {
    const sampleText =
      (targetNode && targetNode.querySelector("text")) ||
      svg.querySelector("g.node text");
    if (!sampleText) return 10;
    const attrFont = parseFloat(sampleText.getAttribute("font-size") || "");
    if (Number.isFinite(attrFont) && attrFont > 0) return attrFont;
    const cssFont = parseFloat(window.getComputedStyle(sampleText).fontSize || "");
    if (Number.isFinite(cssFont) && cssFont > 0) return cssFont;
    return 10;
  }

  function applyReadableZoom(block, targetNode, animate) {
    const canvas = block.querySelector(".bp_graph_canvas");
    const svg = canvas && canvas.querySelector("svg");
    const g = svg && svg.querySelector("g.graph");
    const handles = getZoomHandles(block);
    if (!svg || !g || !handles || !window.d3) return;
    const vb = parseViewBox(svg);
    if (!vb) return;

    const svgRect = svg.getBoundingClientRect();
    if (!(svgRect.width > 0) || !(svgRect.height > 0)) return;
    const baseScale = Math.min(svgRect.width / vb.w, svgRect.height / vb.h);
    if (!(baseScale > 0)) return;

    const gBox = g.getBBox();
    if (!(gBox.width > 0) || !(gBox.height > 0)) return;

    const fontUnits = readNodeFontUnits(svg, targetNode);
    const desiredPxPerUnit = TARGET_LABEL_PX / fontUnits;
    const rawK = desiredPxPerUnit / baseScale;
    const maxZoom = Math.max(128, Math.ceil(rawK * 2));
    if (typeof handles.behavior.scaleExtent === "function") {
      handles.behavior.scaleExtent([0.1, maxZoom]);
    }
    const k = Math.max(1, Math.min(maxZoom, rawK));
    if (k <= 1.25 && !targetNode) return;

    let focusX = gBox.x + gBox.width / 2;
    let focusY = gBox.y + gBox.height / 2;
    if (targetNode && typeof targetNode.getBBox === "function") {
      const nBox = targetNode.getBBox();
      focusX = nBox.x + nBox.width / 2;
      focusY = nBox.y + nBox.height / 2;
    }

    const cx = vb.x + vb.w / 2;
    const cy = vb.y + vb.h / 2;
    const tx = cx - k * focusX;
    const ty = cy - k * focusY;
    const transform = window.d3.zoomIdentity.translate(tx, ty).scale(k);
    if (animate) {
      handles.sel.transition().duration(250).call(handles.behavior.transform, transform);
    } else {
      handles.sel.call(handles.behavior.transform, transform);
    }
  }

  function findFocusNode(svg, query) {
    const nodes = Array.from(svg.querySelectorAll("g.node"));
    if (!nodes.length) return null;
    const q = String(query || "").trim().toLowerCase();
    if (q) {
      return (
        nodes.find(function (n) { return nodeLabel(n).toLowerCase() === q; }) ||
        nodes.find(function (n) { return (n.getAttribute("id") || "").toLowerCase().includes(q); }) ||
        nodes.find(function (n) { return nodeLabel(n).toLowerCase().includes(q); }) ||
        null
      );
    }
    for (const preferred of ["pqxdh_correct_extracted", "pqxdh_correct", "pqxdh_key_agreement"]) {
      const hit = nodes.find(function (n) {
        return nodeLabel(n).toLowerCase().includes(preferred) ||
          (n.getAttribute("id") || "").toLowerCase().includes(preferred);
      });
      if (hit) return hit;
    }
    return nodes[Math.floor(nodes.length / 2)] || nodes[0];
  }

  function populateNodeList(svg, datalist) {
    datalist.textContent = "";
    const seen = new Set();
    svg.querySelectorAll("g.node").forEach(function (node) {
      const label = nodeLabel(node);
      if (!label || seen.has(label)) return;
      seen.add(label);
      const opt = document.createElement("option");
      opt.value = label;
      datalist.appendChild(opt);
    });
  }

  function showRuntimeFallback(canvas) {
    if (canvas.querySelector("svg g.node") || canvas.querySelector(".bp_graph_fallback")) return;
    const p = document.createElement("p");
    p.className = "bp_graph_fallback";
    p.appendChild(document.createTextNode("The interactive dependency graph could not load. See the "));
    const a = document.createElement("a");
    a.href = "Blueprint-Summary/";
    a.textContent = "Blueprint Summary";
    p.appendChild(a);
    p.appendChild(document.createTextNode(" for a static list of all statements and dependencies."));
    canvas.appendChild(p);
  }

  function removeRuntimeFallback(canvas) {
    canvas.querySelectorAll(".bp_graph_fallback").forEach(function (el) { el.remove(); });
  }

  function enhanceGraphBlock(block) {
    if (block.getAttribute("data-bp-nav-enhanced") === "1") return;
    block.setAttribute("data-bp-nav-enhanced", "1");

    const actions = block.querySelector(".bp_graph_controls_actions");
    const canvas = block.querySelector(".bp_graph_canvas");
    if (!actions || !canvas) return;

    let navAttached = false;
    let datalist = null;
    let findInput = null;
    let viewMode = null;
    let focusedNodeRef = null;
    let resizeZoomTimer = null;
    let boundBehavior = null;
    let boundGraphviz = null;
    let lastTransform = null;
    let lastCanvasW = Math.round(canvas.clientWidth);
    let lastCanvasH = Math.round(canvas.clientHeight);
    let lastSvgSizeKey = "";

    function svgSizeKey(svg) {
      if (!svg) return "";
      return (
        (svg.getAttribute("width") || "") + "|" +
        (svg.getAttribute("height") || "") + "|" +
        (svg.getAttribute("viewBox") || "")
      );
    }

    function cancelScheduledReapply() {
      if (resizeZoomTimer) {
        clearTimeout(resizeZoomTimer);
        resizeZoomTimer = null;
      }
    }

    function rememberFocusedNode(node, highlighted) {
      if (!node) return;
      focusedNodeRef = {
        id: (node.getAttribute("id") || "").trim(),
        label: nodeLabel(node),
        highlighted: !!highlighted
      };
    }

    function resolveFocusedNode(svg) {
      if (!svg) return null;
      const nodes = Array.from(svg.querySelectorAll("g.node"));
      if (!nodes.length) return null;
      if (focusedNodeRef) {
        if (focusedNodeRef.id) {
          const byId = nodes.find(function (n) {
            return (n.getAttribute("id") || "").trim() === focusedNodeRef.id;
          });
          if (byId) return byId;
        }
        if (focusedNodeRef.label) {
          const byLabel = nodes.find(function (n) {
            return nodeLabel(n) === focusedNodeRef.label;
          });
          if (byLabel) return byLabel;
        }
      }
      const query = findInput ? findInput.value : "";
      return findFocusNode(svg, query);
    }

    function syncHighlight(svg, target) {
      if (!svg || !target || !focusedNodeRef || !focusedNodeRef.highlighted) return;
      svg.querySelectorAll(".bp_graph_node_highlight").forEach(function (el) {
        if (el !== target) el.classList.remove("bp_graph_node_highlight");
      });
      target.classList.add("bp_graph_node_highlight");
    }

    function applyFocusedZoomNow() {
      if (viewMode !== "focused") return;
      const svg = canvas.querySelector("svg");
      if (!svg || !svg.querySelector("g.node")) return;
      bindZoomListeners();
      const target = resolveFocusedNode(svg);
      if (target) {
        rememberFocusedNode(target, !!(focusedNodeRef && focusedNodeRef.highlighted));
        syncHighlight(svg, target);
      }
      applyReadableZoom(block, target, false);
      lastSvgSizeKey = svgSizeKey(svg);
      lastCanvasW = Math.round(canvas.clientWidth);
      lastCanvasH = Math.round(canvas.clientHeight);
    }

    function bindZoomListeners() {
      const handles = getZoomHandles(block);
      if (!handles) return;
      if (
        handles.behavior &&
        typeof handles.behavior.on === "function" &&
        (handles.behavior !== boundBehavior || !handles.behavior.on("zoom.bpNav"))
      ) {
        boundBehavior = handles.behavior;
        handles.behavior.on("zoom.bpNav", function (ev) {
          const t = ev && ev.transform ? ev.transform : null;
          if (ev && ev.sourceEvent) {
            const changed = !t || !lastTransform ||
              Math.abs(t.k - lastTransform.k) > 1e-4 ||
              Math.abs(t.x - lastTransform.x) > 0.5 ||
              Math.abs(t.y - lastTransform.y) > 0.5;
            if (changed) {
              viewMode = "manual";
              cancelScheduledReapply();
            }
          }
          if (t) {
            lastTransform = { k: t.k, x: t.x, y: t.y };
          }
        });
      }
      if (handles.gv && handles.gv !== boundGraphviz && typeof handles.gv.on === "function") {
        boundGraphviz = handles.gv;
        handles.gv.on("end.bpNav", function () {
          bindZoomListeners();
          if (viewMode === "focused") {
            cancelScheduledReapply();
            applyFocusedZoomNow();
          }
        });
      }
    }

    function scheduleFocusedReapply() {
      if (viewMode !== "focused") return;
      cancelScheduledReapply();
      resizeZoomTimer = setTimeout(function () {
        resizeZoomTimer = null;
        applyFocusedZoomNow();
      }, 80);
    }

    function attachControls() {
      if (navAttached) return;
      navAttached = true;

      const listId = "bp-graph-nodes-" + Math.random().toString(36).slice(2, 8);
      const nav = document.createElement("div");
      nav.className = "bp_graph_nav_tools";

      findInput = document.createElement("input");
      findInput.type = "search";
      findInput.className = "bp_graph_find_input";
      findInput.placeholder = "Find node…";
      findInput.setAttribute("aria-label", "Find node in dependency graph");
      findInput.setAttribute("list", listId);

      datalist = document.createElement("datalist");
      datalist.id = listId;

      function mkBtn(label, aria, onClick) {
        const btn = document.createElement("button");
        btn.type = "button";
        btn.className = "bp_graph_controls_button bp_graph_nav_btn";
        btn.textContent = label;
        btn.setAttribute("aria-label", aria);
        btn.addEventListener("click", onClick);
        return btn;
      }

      function zoomBy(factor) {
        const handles = getZoomHandles(block);
        if (!handles) return;
        viewMode = "manual";
        cancelScheduledReapply();
        bindZoomListeners();
        handles.sel.transition().duration(180).call(handles.behavior.scaleBy, factor);
      }

      function fitAll() {
        const handles = getZoomHandles(block);
        if (!handles || !window.d3) return;
        viewMode = "fit";
        cancelScheduledReapply();
        bindZoomListeners();
        handles.sel.transition().duration(220).call(handles.behavior.transform, window.d3.zoomIdentity);
      }

      function jumpToQuery(rawQuery) {
        const svg = canvas.querySelector("svg");
        if (!svg) return;
        const target = findFocusNode(svg, rawQuery);
        if (!target) return;
        svg.querySelectorAll(".bp_graph_node_highlight").forEach(function (el) {
          el.classList.remove("bp_graph_node_highlight");
        });
        target.classList.add("bp_graph_node_highlight");
        viewMode = "focused";
        rememberFocusedNode(target, true);
        cancelScheduledReapply();
        bindZoomListeners();
        applyReadableZoom(block, target, true);
      }

      findInput.addEventListener("change", function () {
        if (findInput.value.trim()) jumpToQuery(findInput.value);
      });
      findInput.addEventListener("keydown", function (ev) {
        if (ev.key === "Enter" && findInput.value.trim()) {
          ev.preventDefault();
          jumpToQuery(findInput.value);
        }
      });

      const zoomOutBtn = mkBtn("−", "Zoom out", function () { zoomBy(0.72); });
      const zoomInBtn = mkBtn("+", "Zoom in", function () { zoomBy(1.4); });
      const readableBtn = mkBtn("Readable", "Zoom to readable scale", function () {
        const svg = canvas.querySelector("svg");
        const target = svg
          ? (findInput.value.trim() ? findFocusNode(svg, findInput.value) : resolveFocusedNode(svg))
          : null;
        viewMode = "focused";
        if (target) {
          const keepHighlight = !!(
            focusedNodeRef &&
            focusedNodeRef.highlighted &&
            ((focusedNodeRef.id && (target.getAttribute("id") || "").trim() === focusedNodeRef.id) ||
              nodeLabel(target) === focusedNodeRef.label)
          );
          rememberFocusedNode(target, keepHighlight);
          syncHighlight(svg, target);
        }
        cancelScheduledReapply();
        bindZoomListeners();
        applyReadableZoom(block, target, true);
      });
      const fitBtn = mkBtn("Fit all", "Fit entire graph in view", fitAll);
      const expandBtn = mkBtn("Expand", "Toggle full-screen graph", function () {
        const expanded = block.classList.toggle("bp_graph_expanded");
        expandBtn.textContent = expanded ? "Exit full screen" : "Expand";
        expandBtn.setAttribute("aria-pressed", expanded ? "true" : "false");
        if (block.__bpGraphController && typeof block.__bpGraphController.render === "function") {
          setTimeout(function () {
            const svg = canvas.querySelector("svg");
            if (svg) {
              svg.setAttribute("width", String(canvas.clientWidth));
              svg.setAttribute("height", String(canvas.clientHeight));
            }
          }, 40);
        }
      });

      document.addEventListener("keydown", function (ev) {
        if (ev.key === "Escape" && block.classList.contains("bp_graph_expanded")) {
          block.classList.remove("bp_graph_expanded");
          expandBtn.textContent = "Expand";
          expandBtn.setAttribute("aria-pressed", "false");
        }
      });

      nav.appendChild(findInput);
      nav.appendChild(datalist);
      nav.appendChild(zoomOutBtn);
      nav.appendChild(zoomInBtn);
      nav.appendChild(readableBtn);
      nav.appendChild(fitBtn);
      nav.appendChild(expandBtn);
      actions.insertBefore(nav, actions.firstChild);
    }

    let lastSvg = null;
    let fallbackTimer = null;

    function onSvgReady(svg) {
      if (!svg || svg === lastSvg) return;
      const nodes = svg.querySelectorAll("g.node");
      if (!nodes.length) return;
      lastSvg = svg;
      lastSvgSizeKey = svgSizeKey(svg);
      lastCanvasW = Math.round(canvas.clientWidth);
      lastCanvasH = Math.round(canvas.clientHeight);
      if (fallbackTimer) {
        clearTimeout(fallbackTimer);
        fallbackTimer = null;
      }
      removeRuntimeFallback(canvas);
      attachControls();
      populateNodeList(svg, datalist);
      bindZoomListeners();
      if (nodes.length > 40) {
        viewMode = "focused";
        const defaultTarget = findFocusNode(svg, "");
        if (defaultTarget) rememberFocusedNode(defaultTarget, false);
        scheduleFocusedReapply();
      } else {
        viewMode = "fit";
        focusedNodeRef = null;
        cancelScheduledReapply();
      }
    }

    const observer = new MutationObserver(function () {
      const svg = canvas.querySelector("svg");
      if (!svg) return;
      if (svg !== lastSvg) {
        onSvgReady(svg);
        return;
      }
      const nextKey = svgSizeKey(svg);
      if (nextKey !== lastSvgSizeKey) {
        lastSvgSizeKey = nextKey;
        if (viewMode === "focused") {
          cancelScheduledReapply();
          applyFocusedZoomNow();
        }
      }
    });
    observer.observe(canvas, {
      childList: true,
      subtree: true,
      attributes: true,
      attributeFilter: ["width", "height", "viewBox"]
    });

    if (typeof ResizeObserver === "function") {
      const resizeObserver = new ResizeObserver(function () {
        const nextW = Math.round(canvas.clientWidth);
        const nextH = Math.round(canvas.clientHeight);
        if (!(nextW > 0) || !(nextH > 0)) return;
        if (Math.abs(nextW - lastCanvasW) > 1 || Math.abs(nextH - lastCanvasH) > 1) {
          lastCanvasW = nextW;
          lastCanvasH = nextH;
          if (viewMode === "focused") {
            scheduleFocusedReapply();
          }
        }
      });
      resizeObserver.observe(canvas);
    }

    const existing = canvas.querySelector("svg");
    if (existing) onSvgReady(existing);

    fallbackTimer = setTimeout(function () {
      if (!lastSvg) showRuntimeFallback(canvas);
    }, 1800);
  }

  function boot() {
    document.querySelectorAll(".bp_graph_fullwidth").forEach(enhanceGraphBlock);
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", boot, { once: true });
  } else {
    boot();
  }
})();
"#

private def anchorAliasCss : String := r#"
.bp_anchor_alias {
  display: block;
  height: 0;
  margin: 0 !important;
  padding: 0;
  overflow: hidden;
  scroll-margin-top: calc(var(--verso-header-height, 3rem) + 1rem);
}
"#

/- Emit zero-height HTML fragment aliases for declaration anchor IDs from before the leaf table was
removed, whenever the rendered site does not already carry that ID as an external tag. -/
block_extension Block.anchorAlias (ids : Array String) where
  data := Lean.toJson ids
  traverse _ _ _ := pure none
  extraCss := [anchorAliasCss]
  toTeX := none
  toHtml := some <| fun _ _ _ data _ => do
    let ids := (Lean.fromJson? (α := Array String) data).toOption.getD #[]
    let st ← Verso.Doc.Html.HtmlT.state
    let existing : Std.HashSet String :=
      st.externalTags.fold (init := {}) fun acc _ link => acc.insert link.htmlId.toString
    let aliases := ids.filter (!existing.contains ·) |>.map fun frag =>
      Verso.Output.Html.tag "span"
        #[("id", frag), ("class", "bp_anchor_alias"), ("aria-hidden", "true")] .empty
    pure <| .seq aliases

/-- Legacy declaration fragments for §§4.3–4.4. -/
private def legacyDeclAnchors : List (String × Array String) := [
  ("fault_refines",
    #["--informal-external-decl-5702-Protocols___Realization___Refines"]),
  ("pqxdh_session_setup_exp",
    #["--informal-external-decl-5741-Protocols___PQXDH___sessionSetupExp"]),
  ("pqxdh_initial_state_contract",
    #["--informal-external-decl-5761-Protocols___PQXDH___InitialStateContract"]),
  ("pqxdh_hkdf_rfc_contract",
    #["--informal-external-decl-5767-libsignal_protocol___crypto___HkdfSha256RfcContract"]),
  ("pqxdh_hkdf_rfc_okm",
    #["--informal-external-decl-5780-libsignal_protocol___crypto___hkdfSha256Okm",
      "--informal-external-decl-5780-libsignal_protocol___crypto___hkdfExpand",
      "--informal-external-decl-5780-libsignal_protocol___crypto___hkdfT"]),
  ("pqxdh_session_setup_returns_sessions",
    #["--informal-external-decl-5819-Protocols___PQXDH___sessionSetup_returnsSessions"])
]

private def informalBlockLabel? : Block Manual → Option String
  | .other blk _ =>
    if blk.name == ``Informal.Block.informal then
      match Lean.fromJson? (α := Informal.BlockOccurrence) blk.data with
      | .ok occ => if occ.isProof then none else some (toString occ.label)
      | .error _ => none
    else none
  | _ => none

private partial def addLegacyDeclAliasesBlock : Block Manual → Array (Block Manual)
  | .concat bs =>
    #[.concat (bs.foldl (init := #[]) fun acc b => acc ++ addLegacyDeclAliasesBlock b)]
  | blk@(.other _ _) =>
    match informalBlockLabel? blk >>= fun lbl => legacyDeclAnchors.lookup lbl with
    | some ids => #[Block.other (Block.anchorAlias ids) #[], blk]
    | none => #[blk]
  | blk => #[blk]

private partial def addLegacyDeclAliases (doc : Part Manual) : Part Manual :=
  let content := doc.content.foldl (init := #[]) fun acc blk =>
    acc ++ addLegacyDeclAliasesBlock blk
  { doc with content, subParts := doc.subParts.map addLegacyDeclAliases }

/-- Append a static `<noscript>` link to the Blueprint Summary after the dependency graph
so the page keeps a static fallback without altering any book prose or upstream IDs. -/
private def addGraphFallback (doc : Part Manual) : Part Manual :=
  { doc with
    subParts := doc.subParts.map fun p =>
      if p.titleString == "Dependency Graph" then
        { p with content := p.content.push (Block.other LibsignalVerifyBlueprint.Block.graphFallback #[]) }
      else p
  }

def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (addGraphFallback (addLegacyDeclAliases (%doc LibsignalVerifyBlueprint.Blueprint))) args
    (extensionImpls := by exact extension_impls%)
    (config := {
      htmlDepth := 2
      rootTocDepth := some 2
      extraCss := Std.HashSet.ofList [CSS.mk graphLayoutCss]
      extraJs := Std.HashSet.ofList [JS.mk graphLayoutJs]
    })
