module
public import Resonant.Locality.Residual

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


lemma moved_cont (hf : tsupport f ⊆ Ω) (hc : Continuous f) (hu : ContinuousOn u (closure Ω))
    (ho : IsOpen Ω) : Continuous (f*u) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ Ω
  · exact hc.continuousAt.mul (hu.continuousAt (mem_of_superset (ho.mem_nhds hx) subset_closure))
  exact continuousAt_const.congr (zero_near hf hx u).symm

lemma cut_pair (h₁ : tsupport f ⊆ d.Ω) (h₂ : tsupport f ⊆ e.Ω)
    (g : Field N) (u : Field N) : Pairing d (f*u) g = Pairing e u (f*g) := by
  unfold Pairing
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [(zero_near h₁ hx u).eq_of_nhds]; simp),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [(zero_near h₂ hx g).eq_of_nhds]; simp)]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)

lemma mass_eq (h₁ : tsupport f ⊆ B.d.Ω) (h₂ : tsupport f ⊆ B'.d.Ω)
    (h : Continuous (f*u)) :
    pair B' (sample B' (f*u)) (sample B' (f*u)) = pair B (sample B (f*u)) (sample B (f*u)) := by
  have he (C : Base N) := read_sample C h.continuousOn
  rw [pair_rep (he B') (he B'),pair_rep (he B) (he B),cut_pair h₂ h₁]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)

lemma mass_le (hf : SliceCut B.d D b c f) (hD : Label B.d D) (h₂ : tsupport f ⊆ B'.d.Ω)
    (hm : Mode B.d h g a u) : ‖emb B' (sample B' (f*u))‖^2 ≤ 1 := by
  have hh := moved_cont (hf.support hD) hf.reg.continuous (classical_cont hm.1) B.ok.isOpen
  have he := read_sample B hh.continuousOn
  have hu := read_sample B (classical_cont hm.1)
  have hl : ‖emb B (sample B (f*u))‖ ≤ 1 * ‖emb B (sample B u)‖ := by
    apply emb_bound
    intro x
    rw [← he x,← hu x,Pi.mul_apply,abs_mul]
    exact mul_le_mul_of_nonneg_right (hf.abs x) (abs_nonneg _)
  rw [← pair_self,mass_eq (hf.support hD) h₂ hh,pair_self]
  rw [Isolate.pair_one (sample_unit B hm),one_mul] at hl
  exact pow_le_one₀ (norm_nonneg _) hl

lemma sample_sub (B : Base N) (hu : ContinuousOn u B.d.closed) (hv : ContinuousOn w B.d.closed) :
    sample B (u-w) = sample B u - sample B w :=
  sample_of (hu.sub hv) ((read_sample B hu).sub (read_sample B hv))

lemma sample_loss (B : Base N) (hf : Continuous f) (hu : ContinuousOn u B.d.closed) :
    sample B ((1-f)*u) = sample B u - sample B (f*u) := by
  rw [sub_mul,one_mul,sample_sub B hu (hf.continuousOn.mul hu)]

end Corner.Locality
