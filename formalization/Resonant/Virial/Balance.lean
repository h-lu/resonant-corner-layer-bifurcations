module
public import Resonant.Virial.Multiplier

@[expose] public noncomputable section
namespace Corner.Virial
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Counting Physical
variable {A K c a t s : ℝ} {u z : E N} {D : Set (E N)} {U : Family N}
    {f g φ : Field N} {W : Coeff N} {v : Normal} {X : E N → E N}

def balance (d : Data N) (U : Family N) (h a : ℝ) (φ : Field N) (X : E N → E N) (x : E N) :=
  2 * weak d U h a φ (action X φ) x - divergence (weak d U h a φ φ • X) x +
    weak d U h a φ φ x

lemma balance_eq (hx : ContDiff ℝ 1 X) (hf : ContDiffAt ℝ 2 φ x)
    (hz : ContDiffAt ℝ 1 (Z d U h) x) (a : ℝ) :
    balance d U h a φ X x =
      2*h^2 * ⟪gradient φ x,fderiv ℝ X x (gradient φ x)⟫ -
        fderiv ℝ (Z d U h) x (X x) * φ x^2 -
        (divergence X x - 1) * weak d U h a φ φ x := by
  rw [balance,divergence_smul ((density_reg hf hz a).differentiableAt (by decide))
    (hx.differentiable (by decide) x)]
  linear_combination density_direction hx hf hz a

theorem balance_zero (s : Lower d U c C h) (hm : Mode d h (U h) a φ)
    (hz : ∀ x ∈ d.closed, ContDiffAt ℝ 1 (Z d U h) x)
    (hx : ContDiff ℝ 1 X) (hs : tsupport X ⊆ d.Ω) :
    IntegrableOn (balance d U h a φ X) d.Ω ∧ (∫ x in d.Ω, balance d U h a φ X x) = 0 := by
  obtain ⟨hi,he⟩ := weak_test s hm fun x h => action_reg hx (hm.1.1 x h)
  obtain ⟨hj,hj'⟩ := scalar_divergence s.geom hx hs
    (fun x h => density_reg (hm.1.1 x h) (hz _ h) a)
  obtain ⟨hk,hk'⟩ := energy_test s hm
  have ht : Integrable (fun x => 2 * weak d U h a φ (action X φ) x -
      divergence (weak d U h a φ φ • X) x) (volume.restrict d.Ω) :=
    (hi.const_mul _).sub hj
  refine ⟨ht.add hk,?_⟩
  unfold balance
  rw [integral_add ht hk,integral_sub (hi.const_mul _) hj,integral_const_mul,he,hj',hk']
  ring

end Corner.Virial
