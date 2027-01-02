module
public import Resonant.Folds.Spectra
public import Resonant.Folds.Fredholm
public import Corner.Reduction

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}



/-- Action of the scaled physical operator on the C-space domain of the Neumann resolvent. -/
def Acts (h : ℝ) (u v p : X B) := L (h^3) u v = h • S B p

namespace Acts
lemma iff_eq : Acts h u v p ↔ h^3 • v = S B (V (h^3) u*v + h • p) := by
  rw [Acts,L_apply,sub_eq_iff_eq_add',map_add,map_smul]

lemma of_classical (hh : 0 < h) (hv : ClassicalField B.d φ) (hu : ∀ x : B.d.closed, f x = u x)
    (he : ∀ x : B.d.closed, φ x = v x)
    (hp : ∀ x : B.d.closed, (x : E N) ∈ B.d.Ω → P B.d h f φ x = p x) :
    Acts h u v p := by
  rw [iff_eq]
  apply classical_eq_open (pow_pos hh _) hv he
  intro x hx
  have hh' := hp x hx
  rw [P,div_eq_iff hh.ne',Lin] at hh'
  rw [ContinuousMap.add_apply,ContinuousMap.mul_apply,V_apply,ContinuousMap.smul_apply,
    smul_eq_mul,← hu,← he]
  linarith only [hh']

lemma zero (h : ℝ) (u : X B) : Acts h u 0 0 := by simp [Acts]

lemma add (hv : Acts h u v p) (hw : Acts h u w q) : Acts h u (v+w) (p+q) := by
  unfold Acts at *
  rw [map_add,hv,hw,map_add,smul_add]

lemma sub (hv : Acts h u v p) (hw : Acts h u w q) : Acts h u (v-w) (p-q) := by
  unfold Acts at *
  rw [map_sub,hv,hw,map_sub,smul_sub]

lemma smul (hv : Acts h u v p) (c : ℝ) : Acts h u (c • v) (c • p) := by
  unfold Acts at *
  rw [map_smul,hv,map_smul,smul_comm]

lemma sum {I : Type} {v p : I → X B} {s : Finset I}
    (hv : ∀ i ∈ s, Acts h u (v i) (p i)) :
    Acts h u (∑ i ∈ s, v i) (∑ i ∈ s, p i) := by
  unfold Acts at *
  rw [map_sum,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl hv

lemma symm (hv : Acts h u v p) (hw : Acts h u w q) (hh : 0 < h) :
    pair B p w = pair B v q := by
  rw [iff_eq] at hv hw
  have he := S_symmetric (V (h^3) u*v+h • p) (V (h^3) u*w+h • q)
  rw [← hv,← hw,map_smul,map_smul,smul_apply,
    map_add,map_add,add_apply,map_smul,map_smul,smul_apply,
    pair_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at he
  apply mul_left_cancel₀ hh.ne'
  exact (add_right_inj _).mp ((mul_left_cancel₀ (pow_ne_zero 3 hh.ne') he).symm)

lemma shift (hv : Acts h u v p) (w : X B) :
    Acts h (u+h • w) v (p + (2:ℝ) • (w*v)) := by
  rw [iff_eq] at hv ⊢
  rw [hv]
  congr 1
  ext x
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,V_apply,
    smul_eq_mul]
  ring

lemma unshift (hv : Acts h (u+h • w) v p) :
    Acts h u v (p - (2:ℝ) • (w*v)) := by
  rw [iff_eq] at hv ⊢
  rw [hv]
  congr 1
  ext x
  simp only [ContinuousMap.add_apply,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    ContinuousMap.mul_apply,V_apply,smul_eq_mul]
  ring

lemma first (hv : Acts h u v p) (hh : 0 < h) :
    ∃ ψ : Field N, ContDiff ℝ 1 ψ ∧ ∀ x : B.d.closed, ψ x = v x :=
  first_rep (pow_pos hh _) (iff_eq.mp hv)

lemma classical (hv : Acts h u v p) (hh : 0 < h) (hf : ClassicalField B.d f)
    (hu : ∀ x : B.d.closed, f x = u x)
    (hg : ∀ z ∈ B.d.closed, ContDiffAt ℝ 1 g z) (hp : ∀ x : B.d.closed, g x = p x) :
    ∃ ψ : Field N, ClassicalField B.d ψ ∧ (∀ x : B.d.closed, ψ x = v x) ∧
      ∀ x : B.d.closed, P B.d h f ψ x = p x := by
  obtain ⟨w,hw,he⟩ := hv.first hh
  let F := fun x => (h^3-2*(f x-B.d.p x))*w x + h*g x
  have hF : ∀ x ∈ B.d.closed, ContDiffAt ℝ 1 F x := by
    intro x hx
    have hm := (B.ok.mean_smooth _ hx).of_le (by simp : (1:ℕ∞ω) ≤ ∞)
    exact ((contDiffAt_const.sub (contDiffAt_const.mul (((hf.1 _ hx).of_le
      (by decide : (1:ℕ∞ω) ≤ 2)).sub hm))).mul hw.contDiffAt).add (contDiffAt_const.mul (hg x hx))
  obtain ⟨ψ,hψ,hψ',h0⟩ := second_rep (pow_pos hh _) (iff_eq.mp hv) hF
    (fun x => by simp [F,V_apply,hu,he,hp])
  refine ⟨ψ,hψ,hψ',fun x => ?_⟩
  have hl := h0 x
  rw [ContinuousMap.add_apply,ContinuousMap.mul_apply,V_apply,ContinuousMap.smul_apply,
    smul_eq_mul,← hu,← hψ'] at hl
  rw [P,div_eq_iff hh.ne',Lin]
  linarith only [hl]

end Acts


end Corner.Reduce

