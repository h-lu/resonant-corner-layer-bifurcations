module
public import Resonant.Rungs.Ground

@[expose] public noncomputable section
namespace Corner.Rungs
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}


lemma angular (u : graph S.A) (q : Meridian.Index) :
    ⟪vector S.L q,X S.A u⟫_ℂ = Complex.I * q.2 * ⟪vector S.L q,J S.A u⟫_ℂ := by
  have he := (weak_graph u (test S.L q)).2
  have hh : rep (dx (basisFn S.L q)) = (Complex.I * q.2) • vector S.L q := by
    rw [show dx (basisFn S.L q) = (Complex.I * q.2) • basisFn S.L q by
      funext z x; exact basis_x S.L q z x]
    exact ((vector_rep S.L q).smul _).val.symm
  rw [hh,inner_smul_left,map_mul,Complex.conj_I,map_intCast,← vector] at he
  rw [neg_mul,neg_mul] at he
  exact (neg_add_eq_zero.mp he).symm

lemma angular_sum (S : Scale) (u : graph S.A) :
    HasSum (fun q : Meridian.Index => (q.2:ℝ)^2 * amount S u q) (‖X S.A u‖^2) := by
  apply (parseval S.L (X S.A u)).congr
  intro P
  apply Finset.sum_congr rfl
  intro q _
  simp only [angular,amount,norm_mul,Complex.norm_I,one_mul,mul_pow,
    ← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_div_assoc]

lemma central_eq (S : Scale) (M : Cylinder) (h : ℝ) (u : graph S.A) :
    energy (central S M h) u =
      ‖u‖^2 + ((h*M.ρ)^2-1)*‖X S.A u‖^2 - S.d * Rayleigh.mass u := by
  have he := (Complex.ofReal_pow ‖u‖ 2).trans
    ((inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u).symm.trans (graph_inner u u))
  rw [energy,Rayleigh.mass]
  simp only [central,add_apply,smul_apply,inner_add_right,inner_scale_right,
    square_pair,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,← Complex.ofReal_add,Complex.ofReal_re,Complex.ofReal_inj] at he ⊢
  rw [he]
  ring


end Corner.Rungs
