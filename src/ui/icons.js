/**
 * Procedural Sculptural Geometric SVG Piece Renderer
 *
 * Preserves iconic silhouettes for orthodox chess pieces (K, Q, R, B, N, P) and
 * systematically extends that visual grammar to compound pieces (A, C, AM),
 * oblique leapers (CM, Z, G, ...), oblique riders (NR, CR, ZR, GR, ...),
 * and arbitrary procedural (a, b) lattice pieces for huge N.
 */

const PALETTE = {
  w: {
    fill: '#faf5ea',
    fillAlt: '#ebe1cc',
    stroke: '#1e1b18',
    detail: '#1e1b18',
    accent: '#b47d2b',
    badgeBg: '#1e1b18',
    badgeText: '#faf5ea',
  },
  b: {
    fill: '#232832',
    fillAlt: '#333a47',
    stroke: '#0d0f14',
    detail: '#e9dfc9',
    accent: '#e0ad58',
    badgeBg: '#e9dfc9',
    badgeText: '#1a1e26',
  },
};

/**
 * Render an inline SVG string for piece `code` ('K', 'Q', 'NR', etc.) and `color` ('w' | 'b').
 * Optionally pass `def` to display adaptive multi-hop badge (×2, ×3) or procedural lattice angles.
 */
export function renderPieceSVG(code, color = 'w', def = null) {
  const p = PALETTE[color] || PALETTE.w;
  const s = p.stroke;
  const d = p.detail;
  const f = p.fill;
  const fa = p.fillAlt;
  const ac = p.accent;

  // Check if adaptive multi-hop leaper (e.g. Knight x2 on 16x16)
  let hopBadge = '';
  if (def && def.category === 'minor' && def.atoms?.length === 1 && def.atoms[0].maxSteps > 1 && Number.isFinite(def.atoms[0].maxSteps)) {
    const k = def.atoms[0].maxSteps;
    hopBadge = `
      <g class="piece-hop-badge">
        <rect x="27" y="29" width="15" height="12" rx="4" fill="${p.badgeBg}" stroke="${ac}" stroke-width="1"/>
        <text x="34.5" y="37.8" text-anchor="middle" font-size="8.2" font-weight="700" font-family="ui-monospace, monospace" fill="${p.badgeText}">×${k}</text>
      </g>`;
  }

  let body = '';

  switch (code) {
    case 'P':
      body = `
        <path d="M14 37.5h17c0-3.2-2.4-5.2-5-6.2 1.8-1.4 2.7-3.4 2.2-5.6-.4-2-2.2-3.4-4-3.8a4.6 4.6 0 1 0-3.4 0c-1.8.4-3.6 1.8-4 3.8-.5 2.2.4 4.2 2.2 5.6-2.6 1-5 3-5 6.2Z"
          fill="${f}" stroke="${s}" stroke-width="1.65" stroke-linejoin="round"/>
        <path d="M12.5 39.5h20a1 1 0 0 0 0-2h-20a1 1 0 0 0 0 2Z" fill="${fa}" stroke="${s}" stroke-width="1.5"/>
        <path d="M18.2 30.8h8.6" stroke="${d}" stroke-width="1.25" stroke-linecap="round" opacity="0.65"/>`;
      break;

    case 'R':
      body = `
        <path d="M11 39.5h23v-3H11v3Zm2.5-3 1.5-3h15l1.5 3h-18Zm1.5-3V18.5h15v15H15Z"
          fill="${f}" stroke="${s}" stroke-width="1.6" stroke-linejoin="round"/>
        <path d="M12.5 18.5v-8h4.5v3.2h3.5v-3.2h4v3.2h3.5v-3.2h4.5v8h-20Z"
          fill="${f}" stroke="${s}" stroke-width="1.6" stroke-linejoin="round"/>
        <path d="M15 21.5h15M15 30.5h15" stroke="${d}" stroke-width="1.2" opacity="0.65"/>`;
      break;

    case 'N':
      body = `
        <path d="M12 39.5h21v-3H12v3Z" fill="${fa}" stroke="${s}" stroke-width="1.5"/>
        <path d="M14.5 36.5c.4-6.2 3.8-9.5 6.3-12.3-2.4.7-5 1.3-7.4.6-1.5-.5-2-2-1.1-3.4l3.5-5.6c.8-1.4 1.2-3.2 1.3-5.2l3.8 2.6c1.5-.6 3.5-.7 5.3-.2 5.1 1.4 8 6.5 7.4 13.7-.3 3.7-1.6 6.8-2.8 9.8H14.5Z"
          fill="${f}" stroke="${s}" stroke-width="1.65" stroke-linejoin="round"/>
        <circle cx="19.3" cy="17.2" r="1.35" fill="${d}"/>
        <path d="M24.2 15.2c3.2 2 5 6.4 4.5 12.6" fill="none" stroke="${d}" stroke-width="1.35" stroke-linecap="round" opacity="0.7"/>`;
      break;

    case 'B':
      body = `
        <path d="M11.5 39.5c3.8-1.2 7.4-1.2 11 0 3.6-1.2 7.2-1.2 11 0v-2.6c-3.8-1.2-7.4-1.2-11 0-3.6-1.2-7.2-1.2-11 0v2.6Z"
          fill="${fa}" stroke="${s}" stroke-width="1.5" stroke-linejoin="round"/>
        <path d="M15 35.5h15l-1.5-3.2c3.4-2.5 5-6.6 3.8-11-1.1-3.9-4.6-7.6-9.8-10.3-5.2 2.7-8.7 6.4-9.8 10.3-1.2 4.4.4 8.5 3.8 11L15 35.5Z"
          fill="${f}" stroke="${s}" stroke-width="1.65" stroke-linejoin="round"/>
        <circle cx="22.5" cy="8.5" r="2.5" fill="${f}" stroke="${s}" stroke-width="1.5"/>
        <path d="M19.5 22.5h6M22.5 19.5v6M17 31.8h11" stroke="${d}" stroke-width="1.35" stroke-linecap="round"/>`;
      break;

    case 'Q':
      body = `
        <path d="M11 39.5h23v-2.8H11v2.8Z" fill="${fa}" stroke="${s}" stroke-width="1.5"/>
        <path d="M12.5 36.7 8.5 16l7.5 8.5 6.5-12 6.5 12 7.5-8.5-4 20.7h-20Z"
          fill="${f}" stroke="${s}" stroke-width="1.65" stroke-linejoin="round"/>
        <circle cx="8.5" cy="14" r="2.2" fill="${f}" stroke="${s}" stroke-width="1.4"/>
        <circle cx="15.5" cy="11.5" r="2.2" fill="${f}" stroke="${s}" stroke-width="1.4"/>
        <circle cx="22.5" cy="9.5" r="2.4" fill="${f}" stroke="${s}" stroke-width="1.4"/>
        <circle cx="29.5" cy="11.5" r="2.2" fill="${f}" stroke="${s}" stroke-width="1.4"/>
        <circle cx="36.5" cy="14" r="2.2" fill="${f}" stroke="${s}" stroke-width="1.4"/>
        <path d="M14.5 32.5c5.2-1.4 10.8-1.4 16 0" fill="none" stroke="${d}" stroke-width="1.3" stroke-linecap="round"/>`;
      break;

    case 'K':
      body = `
        <path d="M22.5 6v6.5M19.5 8.8h6" stroke="${color === 'b' ? ac : s}" stroke-width="2" stroke-linecap="round"/>
        <path d="M11.5 39.5h22v-3h-22v3Z" fill="${fa}" stroke="${s}" stroke-width="1.5"/>
        <path d="M13.5 36.5c-4.5-4.8-5.7-12-2.2-16 3-3.4 7.7-2.6 11.2 1.8 3.5-4.4 8.2-5.2 11.2-1.8 3.5 4 2.3 11.2-2.2 16h-18Z"
          fill="${f}" stroke="${s}" stroke-width="1.65" stroke-linejoin="round"/>
        <path d="M22.5 22.3v-8.8c-2.2 1.2-3.4 3.5-3.4 6.2 0 1 .4 2 1.2 2.8m2.2-9c2.2 1.2 3.4 3.5 3.4 6.2 0 1-.4 2-1.2 2.8"
          fill="${f}" stroke="${s}" stroke-width="1.45" stroke-linejoin="round"/>
        <path d="M14.5 32.5c5-1.5 11-1.5 16 0M15.5 29c4.4-1.2 9.6-1.2 14 0"
          fill="none" stroke="${d}" stroke-width="1.25" stroke-linecap="round"/>`;
      break;

    case 'A': // Archbishop = Bishop ⊕ Knight (Mitre crowned with oblique diagonal + steed crest)
      body = `
        <path d="M11 39.5h23v-2.8H11v2.8Z" fill="${fa}" stroke="${s}" stroke-width="1.5"/>
        <path d="M14 36.7c.5-4.8 3.2-7.8 5.2-10-2.5.4-5.2.3-6.7-1.1-1.3-1.2-1.2-3.2.2-4.6l4.6-4.5-1.2-4.8 4.4 2.3 2-5.5 4.2 5.2c4.4 2.4 7.3 7 6.8 13.5-.3 3.4-1.4 6.5-2.6 9.5H14Z"
          fill="${f}" stroke="${s}" stroke-width="1.65" stroke-linejoin="round"/>
        <circle cx="22.5" cy="7.5" r="2.1" fill="${ac}" stroke="${s}" stroke-width="1.2"/>
        <path d="M22.5 16.5l4 4-4 4-4-4 4-4Z" fill="none" stroke="${ac}" stroke-width="1.45" stroke-linejoin="round"/>
        <path d="M16 32.8h13.5" stroke="${d}" stroke-width="1.25" stroke-linecap="round"/>`;
      break;

    case 'C': // Chancellor = Rook ⊕ Knight (Crenellated turret crowning a steed body)
      body = `
        <path d="M11 39.5h23v-2.8H11v2.8Z" fill="${fa}" stroke="${s}" stroke-width="1.5"/>
        <path d="M14 36.7c.4-5.6 3.5-8.8 5.8-11.2-2.6.5-5 .8-7-.2-1.2-.6-1.6-2-.8-3.2l3.8-5.4h-2.3v-6.5h4.2v2.8h3.1v-2.8h3.4v2.8h3.1v-2.8h4.2v6.5h-1.8c3 2.8 4.6 6.8 4.1 12.2-.3 2.8-1.1 5.4-2.1 7.8H14Z"
          fill="${f}" stroke="${s}" stroke-width="1.6" stroke-linejoin="round"/>
        <path d="M15.8 16.7h13.4M24.5 21c2.5 2 3.8 5.2 3.5 10.2" fill="none" stroke="${d}" stroke-width="1.3" stroke-linecap="round"/>
        <circle cx="19.2" cy="20.6" r="1.2" fill="${ac}"/>`;
      break;

    case 'AM': // Amazon = Queen ⊕ Knight (Triple royal spire over knight crest)
      body = `
        <path d="M11 39.5h23v-2.8H11v2.8Z" fill="${fa}" stroke="${s}" stroke-width="1.5"/>
        <path d="M13.5 36.7 10.5 15l6.5 6 5.5-10.5L28 21l6.5-6-3 21.7h-18Z"
          fill="${f}" stroke="${s}" stroke-width="1.6" stroke-linejoin="round"/>
        <polygon points="22.5,19 27,25.5 22.5,31.5 18,25.5" fill="${ac}" stroke="${s}" stroke-width="1.2" opacity="0.9"/>
        <circle cx="10.5" cy="13" r="2" fill="${ac}" stroke="${s}" stroke-width="1.3"/>
        <circle cx="22.5" cy="8.5" r="2.3" fill="${ac}" stroke="${s}" stroke-width="1.3"/>
        <circle cx="34.5" cy="13" r="2" fill="${ac}" stroke="${s}" stroke-width="1.3"/>`;
      break;

    case 'NR': // Nightrider = R(1,2) (Winged velocity steed with parallel oblique rays)
      body = `
        <path d="M11 39.5h23v-2.8H11v2.8Z" fill="${fa}" stroke="${s}" stroke-width="1.5"/>
        <path d="M13.5 36.7c.8-5.5 3.6-8.6 6-11.2-2.6.6-5.2.9-7.2-.1-1.3-.6-1.5-2.1-.6-3.3l4.6-6.2 1.8-6.4 4.2 3.1c2.8-1 6-1 8.8.4l3.4-2.2-1.4 5.8c2.1 2.7 3 6.5 2.1 11.4-.6 3.1-1.8 6-3.2 8.7H13.5Z"
          fill="${f}" stroke="${s}" stroke-width="1.6" stroke-linejoin="round"/>
        <path d="M23 18.5l8-3.8M24.2 23.5l8-3.8M24.8 28.5l7.2-3.4" stroke="${ac}" stroke-width="1.75" stroke-linecap="round"/>
        <circle cx="19" cy="17.8" r="1.3" fill="${d}"/>`;
      break;

    case 'CM': // Camel = L(1,3) (Twin-hump / high-arc dromedary oblique prism)
    case 'CR': { // Camelrider = R(1,3) (with oblique rider ray chevrons)
      const isRider = code === 'CR';
      body = `
        <path d="M11.5 39.5h22v-2.8h-22v2.8Z" fill="${fa}" stroke="${s}" stroke-width="1.5"/>
        <path d="M14 36.7c.5-4.5 2-7.8 3.2-11.2-2.5-.2-4.6-1.5-4.6-3.6 0-1.9 1.6-3.2 3.8-3.6l2.4-7.8c1.2-1.5 3.6-1.5 4.8 0l2.2 6.8c2.6-1.4 5.8-.5 6.8 2.4 1.3 3.7.4 10.6-1.8 17H14Z"
          fill="${f}" stroke="${s}" stroke-width="1.6" stroke-linejoin="round"/>
        <circle cx="21.2" cy="14.2" r="1.2" fill="${d}"/>
        ${isRider
          ? `<path d="M23.5 22.5l8-2.8M23.5 27.5l8-2.8M23.5 32.5l7.2-2.5" stroke="${ac}" stroke-width="1.75" stroke-linecap="round"/>`
          : `<path d="M18 27.5c2.4-3.4 6.6-3.4 9 0" fill="none" stroke="${ac}" stroke-width="1.6" stroke-linecap="round"/>`}`;
      break;
    }

    case 'Z': // Zebra = L(2,3) (Bold diagonally striped steed shield)
    case 'ZR': { // Zebrarider = R(2,3)
      const isRider = code === 'ZR';
      body = `
        <path d="M11.5 39.5h22v-2.8h-22v2.8Z" fill="${fa}" stroke="${s}" stroke-width="1.5"/>
        <path d="M14.5 36.7c.5-5.2 2.4-9.2 4.5-12.5-2.8.2-5.4-.8-6-2.8-.6-1.8.8-3.8 3.2-4.8l4.5-6.6 2.8 2.6c4.2-1 8.4 1.5 9.5 6.6 1 4.6-.2 11.4-2.5 17.5h-16Z"
          fill="${f}" stroke="${s}" stroke-width="1.6" stroke-linejoin="round"/>
        <path d="M20.5 18.5l8.5 3.2M19.5 23.8l9.8 3.6M18 29.2l10.2 3.8" stroke="${isRider ? ac : d}" stroke-width="1.7" stroke-linecap="round"/>
        ${isRider ? `<circle cx="31.5" cy="12" r="2.2" fill="${ac}" stroke="${s}" stroke-width="1.1"/>` : ''}`;
      break;
    }

    case 'G': // Giraffe = L(1,4) (Tall slender twin-horn geometric spire)
    case 'GR': { // Girafferider = R(1,4)
      const isRider = code === 'GR';
      body = `
        <path d="M11.5 39.5h22v-2.8h-22v2.8Z" fill="${fa}" stroke="${s}" stroke-width="1.5"/>
        <path d="M15.5 36.7l3-19.5-3.8-1.4c-1.4-.6-1.8-2-.9-3.1l4.8-3.8 1.4-2.9 1.8 2.4 2.4-2.4 1.2 3.4c2.8 1.4 4.2 4.4 3.4 8.5l1.2 18.8H15.5Z"
          fill="${f}" stroke="${s}" stroke-width="1.6" stroke-linejoin="round"/>
        <circle cx="21" cy="13.5" r="1.2" fill="${d}"/>
        ${isRider
          ? `<path d="M20 22.5l8-2M19.5 28l9-2.2M19 33.2l9.5-2.4" stroke="${ac}" stroke-width="1.7" stroke-linecap="round"/>`
          : `<circle cx="22.8" cy="22" r="1.5" fill="${ac}"/><circle cx="24.2" cy="27.5" r="1.6" fill="${ac}"/><circle cx="21.5" cy="31.8" r="1.4" fill="${ac}"/>`}`;
      break;
    }

    default: {
      // Procedural geometric crest for arbitrary higher lattice pieces L(a,b) / R(a,b) (N >= 32)
      const atom = def?.atoms?.[0] || { a: 3, b: 4, maxSteps: 1 };
      const isRider = atom.maxSteps > 1 && def?.category === 'oblique-rider';
      const angle = Math.atan2(atom.a, atom.b);
      const xOff = Math.round(Math.sin(angle) * 11);
      const yOff = Math.round(Math.cos(angle) * 11);
      const label = def?.symbol || code;
      body = `
        <path d="M11 39.5h23v-2.8H11v2.8Z" fill="${fa}" stroke="${s}" stroke-width="1.5"/>
        <polygon points="22.5,8 ${22.5 + xOff + 4},${22 - yOff + 5} 32.5,36.7 12.5,36.7 ${22.5 - xOff - 4},${22 - yOff + 5}"
          fill="${f}" stroke="${s}" stroke-width="1.6" stroke-linejoin="round"/>
        ${isRider
          ? `<path d="M11 16l23 0M13 21l19 0" stroke="${ac}" stroke-width="1.5" stroke-linecap="round" opacity="0.85"/>`
          : ''}
        <circle cx="22.5" cy="12" r="2.2" fill="${isRider ? ac : fa}" stroke="${s}" stroke-width="1.2"/>
        <text x="22.5" y="31" text-anchor="middle" font-size="8.6" font-weight="800" font-family="ui-monospace, monospace" fill="${d}">${label}</text>`;
      break;
    }
  }

  return `<svg viewBox="0 0 45 45" class="piece-svg piece-${color}" aria-label="${color === 'w' ? 'White' : 'Black'} ${def?.name || code}">${body}${hopBadge}</svg>`;
}
