module
public import Resonant.Scalar.Resolvent

@[expose] public noncomputable section
namespace Corner.ScalarModel
open Set Filter Topology Metric
open scoped Classical NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 300000
open Corner.Germ Quadratic
variable {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]


variable {p : Param A} {q : ℝ} {u : A} {z : Arg A}

lemma diff_W : ∀ᶠ z in 𝓝 (0:Arg A), DifferentiableAt ℝ (fun t => W (z.1,t)) z.2 := by
  filter_upwards [W_reg.eventually (by simp)] with z hz
  exact (hz.comp (f := fun t => (z.1,t)) z.2
    (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)

omit [CompleteSpace A] in
lemma square_tangent {g : ℝ → A} (hg : HasDerivAt g u q) :
    HasDerivAt (fun t => (g t)^2) ((2:ℝ) • (g q * u)) q := by
  simpa only [sq,mul_comm u,two_smul] using hg.fun_mul hg

lemma diff_Z (hw : HasDerivAt (fun t => W (p,t)) u q) :
    HasDerivAt (fun t => Z (p,t)) (-op p ((2:ℝ) • (W (p,q)*u))) q := by
  have hh := ((hasDerivAt_const q (op p)).clm_apply (square_tangent hw)).const_sub (force p)
  simpa only [zero_apply,zero_add] using! hh

lemma tangent (hw : HasDerivAt (fun t => W (p,t)) u q)
    (he : ∀ᶠ t in 𝓝 q, W (p,t) = t • vec p + δ p^3 • Z (p,t))
    (hi : (lin ((p,q),0)).IsInvertible) : D ((p,q),0) = u := by
  have hd := (((hasDerivAt_id' q).smul_const (vec p)).add
    ((diff_Z hw).const_smul (δ p^3))).congr_of_eventuallyEq he
  have h₁ := hw.unique hd
  rw [one_smul,smul_neg] at h₁
  apply hi.inverse_apply_eq.mpr
  change vec p = u - δ p^3 • op p (mult ((p,q),0) * u)
  simp only [mult,mul_zero,zero_smul,zero_sub,neg_mul,smul_mul_assoc,map_neg,smul_neg]
  exact (sub_eq_iff_eq_add.mpr (by rw [← h₁])).symm

lemma tangents : ∀ᶠ z in 𝓝 (0:Arg A),
    HasDerivAt (fun t => W (z.1,t)) (D (z,0)) z.2 ∧
    HasDerivAt (fun t => Z (z.1,t)) (R (z,0)) z.2 := by
  have ht : Tendsto (fun z : Arg A => (z,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [diff_W,W_split.eventually_nhds,ht.eventually invertible] with z hw he hi
  have h₁ := tangent hw.hasDerivAt ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he) hi
  have h₂ : HasDerivAt (fun t => W (z.1,t)) (D (z,0)) z.2 := by
    rw [h₁]
    exact hw.hasDerivAt
  refine ⟨h₂,?_⟩
  rw [R_eq]
  simp only [mul_zero,zero_smul,zero_sub,map_neg]
  exact diff_Z h₂


lemma diff_change (hi : (lin ((p,q),0)).IsInvertible)
    (hz : HasDerivAt (fun t => Z (p,t)) (R ((p,q),0)) q) :
    HasDerivAt (fun t => change (p,t))
      ((2:ℝ) • (Z (p,q) * D ((p,q),0) + q • (vec p * R ((p,q),0)))) q := by
  have hd := (((hasDerivAt_id' q).const_mul 2).fun_smul
    (hz.const_mul (vec p))).add ((square_tangent hz).const_smul (δ p^3))
  refine hd.congr_deriv ?_
  rw [D_split hi]
  dsimp only
  rw [mul_add,mul_smul_comm,mul_comm (Z (p,q)) (vec p)]
  module

lemma rhs_zero : ∀ᶠ z in 𝓝 (0:Arg A), rhs (z,0) = dx f z := by
  have ht : Tendsto (fun z : Arg A => (z,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [tangents,ht.eventually invertible] with z hz hi
  have hc := (hasDerivAt_const z.2 (test z.1)).clm_apply (diff_change hi hz.2)
  have hd := hasDerivAt_id' z.2
  have hh := ((((hd.const_mul z.1.2).const_add (shift z.1)).add (hd.pow 2)).add hc).deriv
  simp only [mul_one,Nat.cast_ofNat,show 2-1 = (1:ℕ) from rfl,pow_one,zero_apply,
    zero_add,map_smul,smul_eq_mul] at hh
  exact hh.symm

end Corner.ScalarModel
