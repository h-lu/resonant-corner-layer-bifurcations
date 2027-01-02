module
public import Resonant.Annulus.Cut
@[expose] public noncomputable section
namespace Corner.Annulus
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open MeasureTheory Physical Outside Locality
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k J : ℕ} {a b c ρ r s t h C L γ ε K P : ℝ} {T : Collar d}
  {H : ℕ → ℝ} {Y : Set (Field N)} {ι : Type}

structure Frame (d : Data N) (D : Set (E N)) (ρ : ℝ) where
  tube : Collar d
  outer : ℝ
  stop : ℝ
  gate : Field N
  ext : Field N
  inner : SliceCut d D ρ outer gate
  outerCut : SliceCut d D outer stop ext

lemma make_frame (hd : Geometry d) (hl : Label d D) (hr : ρ ∈ Ioo 0 d.r₀) :
    Nonempty (Frame d D ρ) := by
  obtain ⟨b,hb,hb'⟩ := exists_between hr.2
  obtain ⟨c,hc,hc'⟩ := exists_between hb'
  obtain ⟨f,hf⟩ := cut hd hl hr.1 hb hb'
  obtain ⟨g,hg⟩ := cut hd hl (hr.1.trans hb) hc hc'
  obtain ⟨T⟩ := collar hd
  exact ⟨T,b,c,f,g,hf,hg⟩

def rescale (χ : Line) (f : Field N) (h : ℝ) := fun x => χ (f x / h)

lemma rescale_reg (hχ : ContDiff ℝ ∞ χ) (hf : ContDiff ℝ ∞ f) (h : ℝ) :
    ContDiff ℝ ∞ (rescale χ f h) := hχ.comp (hf.div_const _)

namespace Frame
variable (A : Frame d D ρ)

def phase := A.ext * coord A.tube
def factor := A.ext * coeff A.tube

def first (χ : Line) (h : ℝ) (ψ : Field N) :=
  (A.gate * ψ) * (A.factor * rescale χ A.phase h)

def second (χ : Line) (h : ℝ) := A.gate * rescale χ A.phase h

lemma first_reg (hd : Geometry d) (hl : Label d D) (hχ : ContDiff ℝ ∞ χ)
    (hψ : Smooth d.Ω ψ) (h : ℝ) : ContDiff ℝ ∞ (A.first χ h ψ) := by
  have ht := scaled_cut hd hl A.outerCut A.tube
  exact (cut_smooth A.inner (fun x hx => hψ x (strip_domain hd hl A.inner.stop hx))).mul
    (ht.2.mul (rescale_reg hχ ht.1 h))

lemma second_reg (hd : Geometry d) (hl : Label d D) (hχ : ContDiff ℝ ∞ χ) (h : ℝ) :
    ContDiff ℝ ∞ (A.second χ h) :=
  A.inner.reg.mul (rescale_reg hχ (scaled_cut hd hl A.outerCut A.tube).1 h)

lemma in_annulus (hl : Label d D) (hr : Radii d χ₁ χ₂ a b)
    (ht : χ ∈ ({χ₁,χ₂} : Set Line)) (hh : 0 < h)
    (hx : A.gate x ≠ 0) (hz : rescale χ A.phase h x ≠ 0) :
    x ∈ d.tube D (Icc (a*h) (b*h)) := by
  obtain ⟨y,hy,t,ht',rfl⟩ := A.inner.supp (subset_tsupport _ hx)
  have hread := (read_coord hl A.outerCut A.tube hy (abs_le.mpr ht')).1
  refine ⟨y,hy,t,hr.bounds χ ht y (hl.1 hy) h hh t ?_,rfl⟩
  simpa only [rescale,phase,hread,Zoom.root] using hz

lemma both_off (hl : Label d D) (hr : Radii d χ₁ χ₂ a b)
    (hh : 0 < h) (hx : x ∉ d.tube D (Icc (a*h) (b*h))) (ψ : Field N) :
    A.first χ₁ h ψ x = 0 ∧ A.second χ₂ h x = 0 := by
  simp only [first,second,Pi.mul_apply]
  by_cases hg : A.gate x = 0
  · simp [hg]
  have hzero (χ) (ht : χ ∈ ({χ₁,χ₂} : Set Line)) : rescale χ A.phase h x = 0 :=
    Classical.byContradiction fun e => hx (A.in_annulus hl hr ht hh hg e)
  simp [hzero χ₁ (by simp),hzero χ₂ (by simp)]

end Frame

end Corner.Annulus
