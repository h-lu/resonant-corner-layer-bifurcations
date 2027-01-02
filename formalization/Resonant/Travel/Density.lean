module
public import Resonant.Travel.Sup
public import Resonant.Locality.Rate

@[expose] public noncomputable section
namespace Corner.Travel
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
open Physical Outside Nonlinear Folds Reduce Away Locality RankOne Mobile
variable {N : ℕ} {d e : Data N} {x y z : E N} {u w f g φ ψ : Field N}
  {U V : Refs N} {S : Set (Data N)} {v : Normal} {δ : Line}
  {i j k n : ℕ} {a b c h r s t L K C ε : ℝ}
  {ι : Type} {R : Regime ι} {B B' : ι → Base N} {D T T' : ι → Set (E N)}
  {F G : ι → Family N} {Y W : ι → Field N} {α β : ι → ℝ} {I : ι → ℕ}

abbrev weight (R : Regime ι) (U : Refs N) (B : ι → Base N) (D : ι → Set (E N)) :=
  fun i => Locality.factor (B i).d (reference U B D i) (R.h i)

abbrev integrand (R : Regime ι) (U : Refs N) (B : ι → Base N)
    (D : ι → Set (E N)) (Y : ι → Field N) :=
  fun i => density (B i).d (reference U B D i) (R.h i) (Y i)

lemma Trial.virial (P : Trial R v S U a δ B D F) :
    ∀ᶠ i in R.l, Virial.Regular (B i).d (reference U B D i) (R.h i) := by
  filter_upwards [P.mem,P.label,R.down.eventually P.setup.refs.some.regular] with i hm hl hi
  exact (hi _ hm _ hl).2

lemma Trial.weight_bound (P : Trial R v S U a δ B D F) :
    Bound R false (closed B) (weight R U B D) :=
  P.reference_bound.2.sub (P.reference_bound.1.mul_left (Cost.const _ (2:ℝ)))

lemma LowMode.integrable (M : LowMode R v S U a δ B D F α Y) :
    ∀ᶠ i in R.l, IntegrableOn (integrand R U B D Y i) (domain B i) := by
  filter_upwards [M.trial.virial,M.event] with i hi hm
  exact density_int (B i).ok hi hm.2.1

lemma LowMode.far (M : LowMode R v S U a δ B D F α Y) (hr : 0 < r) :
    Cost R true (fun i => ∫ x in domain B i \ tube B D r i, integrand R U B D Y i x) := by
  let T := fun i => domain B i \ tube B D r i
  have ht : ∀ᶠ i in R.l, T i ⊆ (B i).d.closed :=
    Eventually.of_forall fun _ => sdiff_subset.trans subset_closure
  have hh := restricted (M.off hr) (T' := T)
    (Eventually.of_forall fun _ _ hx => ⟨subset_closure hx.1,hx.2⟩)
  exact integrate M.trial.setup.data M.trial.mem ht (Y := integrand R U B D Y)
    (hh.mul_left ((restricted M.trial.weight_bound ht).mul (restricted M.cost ht)))

namespace Joined
variable (H : Joined R v S U V a δ B B' D F G r f L I α β Y W)
include H

lemma weighted : Bound R true (tube B D r) (fun i =>
    (weight R U B D i - weight R V B' D i) * Y i) := by
  obtain ⟨h₁,h₂⟩ := H.link.reference_match H.left H.link.closure H.link.closure'
  refine (h₂.sub (h₁.mul_left (Cost.const _ (2:ℝ)))).congr ?_
  exact Eventually.of_forall fun p => by
    simp only [eval,weight,potential,drift,reference,Locality.factor,Pi.mul_apply,Pi.sub_apply]
    ring

lemma squares : Bound R true (tube B D r) (fun i x => (Y i x)^2 - (W i x)^2) := by
  have h₁ := restricted H.left.cost H.link.closure
  have h₂ := restricted H.right.cost H.link.closure'
  have hs := extend (sign_poly R B D r Y W) (tube B D r)
  refine (H.small.mul (h₁.add (hs.mul h₂))).congr ?_
  refine Eventually.of_forall fun p => ?_
  have ht : sign B D r Y W p.1 ^ 2 = 1 := by rw [← sq_abs,sign,sign_abs,one_pow]
  simp only [eval,difference,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [mul_comm (_-_) (_+_),← sq_sub_sq,mul_pow,ht,one_mul]

lemma density_match : Bound R true (tube B D r)
    (fun i => integrand R U B D Y i - integrand R V B' D W i) := by
  have hm := H.weighted.mul (restricted H.left.cost H.link.closure)
  have he := H.squares.mul_left (restricted H.link.right.weight_bound H.link.closure')
  refine (hm.add he).congr ?_
  exact Eventually.of_forall fun _ => by
    simp only [eval,integrand,density,weight,Pi.sub_apply,Pi.mul_apply]
    ring

end Joined

end Corner.Travel
