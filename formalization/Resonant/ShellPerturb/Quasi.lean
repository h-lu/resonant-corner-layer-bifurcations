module
public import Resonant.SeedEstimate.Compress
public import Resonant.Locality.Ordered

@[expose] public noncomputable section
namespace Corner.ShellPerturb
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
open Physical Nonlinear Folds Reduce Locality
variable {N i j k l n m : ℕ} {d e : Data N} {B B' : Base N} {v : Normal}
  {a b c r s t ε δ μ h C M : ℝ} {φ ψ u w p q z : Field N} {F G R U : Family N}
  {x y : E N} {J : Finset ℕ}


lemma classical_eq (he : d.Ω = e.Ω) : ClassicalField d u ↔ ClassicalField e u := by
  unfold ClassicalField Neumann Data.closed
  rw [he]

lemma pair_eq (he : d.Ω = e.Ω) (φ ψ : Field N) : Pairing d φ ψ = Pairing e φ ψ := by
  rw [Pairing,Pairing,he]

lemma measured (B : Base N) (hu : ContinuousOn u B.d.closed) :
    ‖emb B (sample B u)‖ = norm₂ B.d u := by
  rw [norm₂,← pair_rep (read_sample B hu) (read_sample B hu),pair_self,Real.sqrt_sq (norm_nonneg _)]

lemma energy (he : B.d.Ω = d.Ω) (hm : Mode d h u b φ) :
    ‖emb B (sample B φ)‖^2 = 1 := by
  have hc := classical_cont ((classical_eq he).mpr hm.1)
  rw [← pair_self,pair_rep (read_sample B hc) (read_sample B hc),pair_eq he,hm.2.1]

lemma discrepancy (hm : Mode d h (F h) b φ) (hx : x ∈ d.Ω) :
    defect e G h b φ x = (Z e G h x - Z d F h x) * φ x := by
  rw [defect,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← hm.2.2 x hx,P,P,Lin,Lin,Z,Z]
  ring

lemma into_quasi (he : B.d.Ω = d.Ω) (hg : ClassicalField B.d (G h))
    (hm : Mode d h (F h) b φ) (hb : norm₂ d ((Z B.d G h - Z d F h) * φ) ≤ ε) :
    Quasi B h G b φ ε := by
  have hc := (classical_eq he).mpr hm.1
  refine ⟨hg,hc,?_,?_⟩
  · rw [energy he hm,sub_self,abs_zero]
    exact (Real.sqrt_nonneg _).trans hb
  rw [measured B (defect_cont B hg hc b),norm₂,pair_eq he]
  refine le_trans (le_of_eq (congrArg Real.sqrt ?_)) hb
  exact setIntegral_congr_fun (by rw [← he]; exact B.ok.isOpen.measurableSet)
    fun x hx => by simp only [discrepancy hm hx,Pi.mul_apply,Pi.sub_apply]

lemma flip_norm (d : Data N) (p q φ : Field N) :
    norm₂ d ((p-q) * φ) = norm₂ d ((q-p) * φ) := by
  rw [norm₂,norm₂,Pairing,Pairing]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.mul_apply,Pi.sub_apply]
  ring


end Corner.ShellPerturb
