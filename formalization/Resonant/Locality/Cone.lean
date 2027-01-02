module
public import Resonant.Locality.Absolute

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


def Inward (Ω : Set (E N)) (x y : E N) :=
  ∀ᶠ p : E N × ℝ in 𝓝 (x,0), p.1 ∈ Ω → 0 ≤ p.2 → p.1 + p.2 • y ∈ Ω

lemma translate (x y : E N) :
    Tendsto (fun p : E N × ℝ => p.1 + p.2 • y) (𝓝 (x,0)) (𝓝 x) := by
  have he : Continuous (fun p : E N × ℝ => p.1 + p.2 • y) := by fun_prop
  simpa using he.tendsto (x,0)

lemma within (hf : ContDiffAt ℝ ∞ f x) (ho : ∀ᶠ z in 𝓝 x, z ∈ Ω ↔ f z < 0)
    (hy : fderiv ℝ f x y < 0) : Inward Ω x y := by
  let L := fderiv ℝ f x
  have hh : HasStrictFDerivAt f L x :=
    hf.hasStrictFDerivAt (hf.differentiableAt (by simp)).hasFDerivAt (by simp)
  let C := -L y/(‖y‖+1)
  have hc : 0 < C := div_pos (neg_pos.mpr hy) (by positivity)
  have hb : C * ‖y‖ ≤ -L y := by
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hc.le).trans_eq
      (div_mul_cancel₀ _ (by positivity : ‖y‖+1 ≠ 0))
  have ht : Tendsto (@Prod.fst (E N) ℝ) (𝓝 (x,0)) (𝓝 x) := continuousAt_fst
  filter_upwards [ht.eventually ho,(translate x y).eventually ho,
    ((translate x y).prodMk_nhds ht).eventually (hh.isLittleO.def hc)] with p h₁ h₂ he hΩ hp
  change ‖f (p.1 + p.2 • y) - f p.1 - L (p.1 + p.2 • y - p.1)‖ ≤
    C * ‖p.1 + p.2 • y - p.1‖ at he
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hp,map_smul,smul_eq_mul,Real.norm_eq_abs] at he
  apply h₂.mpr
  linarith only [(abs_le.mp he).2,h₁.mp hΩ,mul_le_mul_of_nonneg_left hb hp]

lemma split_directions (hd : Geometry d) (hx : x ∈ d.closed) (z : E N) :
    ∃ y, Inward d.Ω x (y+z) ∧ Inward d.Ω x y := by
  by_cases hi : x ∈ d.Ω
  · have h (v : E N) : Inward d.Ω x v :=
      ((translate x v).eventually (hd.isOpen.eventually_mem hi)).mono fun _ hv _ _ => hv
    exact ⟨0,h _,h _⟩
  obtain ⟨_,f,hf,_,hn,ho,_⟩ := hd.domain.2.2.2 x (hd.isOpen.frontier_eq.symm ▸ ⟨hx,hi⟩)
  let L := fderiv ℝ f x
  have hp : 0 < L (gradient f x) := grad_dir_pos hn
  let y := ((-|L z|-1)/L (gradient f x)) • gradient f x
  have he : L y = -|L z|-1 := by
    rw [show y = _ • _ from rfl,map_smul,smul_eq_mul,div_mul_cancel₀ _ hp.ne']
  refine ⟨y,within hf ho ?_,within hf ho ?_⟩
  · change L _ < 0
    rw [map_add,he]
    linarith [le_abs_self (L z)]
  change L _ < 0
  linarith [abs_nonneg (L z)]

end Corner.Locality
