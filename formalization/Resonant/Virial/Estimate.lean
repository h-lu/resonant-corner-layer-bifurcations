module
public import Resonant.Virial.Combine
public import Resonant.Virial.Moment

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
open RefBuild Outside
variable {T : Collar d} {χ : Line} {B : ℝ}

lemma loss_pos (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hK : 0 < K) :
    0 < loss (lin B K) (pot A B C) C := by
  unfold loss lin pot
  positivity

lemma Control.integral (p : Control d U c C A h) (hb : Bounds T B) (hg : Mask χ K)
    (ha : |a| ≤ 1) (hm : Mode d h (U h) a φ) :
    2 * (∫ x, side T h φ x) ≤ speedForm d U h φ +
      loss (lin B K) (pot A B C) C * Real.sqrt h * (∫ x in d.Ω, moment d h φ x) := by
  let X := stretch T χ (Real.sqrt h)
  let L := loss (lin B K) (pot A B C) C * Real.sqrt h
  obtain ⟨hi,he⟩ := speed_value p.toLower p.reg hm
  obtain ⟨hj,hj'⟩ := balance_zero p.toLower hm (fun _ hx => p.reg.space hx)
    (stretch_reg T hg (Real.sqrt_pos.mpr p.pos) p.tube)
    ((stretch_support T hg (Real.sqrt_pos.mpr p.pos) p.tube).trans (band_in T))
  have hk : Integrable (fun x => speedDensity d U h φ x - balance d U h a φ X x)
      (volume.restrict d.Ω) := Integrable.sub hi hj
  have hl := (int p.geom (moment_cont p.geom h hm.1)).const_mul L
  have ht : Integrable (fun x => speedDensity d U h φ x - balance d U h a φ X x +
      L * moment d h φ x) (volume.restrict d.Ω) := hk.add hl
  have hv := setIntegral_mono_on ((side_int p.geom T h hm.1).integrableOn.const_mul 2)
    ht p.geom.isOpen.measurableSet (fun x hx => p.error hb hg (subset_closure hx) ha hm.1)
  have hz (x : E N) (hx : x ∉ d.Ω) : side T h φ x = 0 :=
    indicator_of_notMem (fun hy => hx (band_in T hy)) _
  rw [integral_const_mul,integral_add hk hl,integral_sub hi hj,hj',sub_zero,
    integral_const_mul,setIntegral_eq_integral_of_forall_compl_eq_zero hz] at hv
  rw [he]
  exact hv

theorem estimate (hd : Geometry d) (T : Collar d) (hu : Reference v d D U) :
    ∃ M > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ a, |a| ≤ 1 → ∀ φ, Mode d h (U h) a φ →
      2 * (∫ x, side T h φ x) ≤ speedForm d U h φ + M * Real.sqrt h := by
  obtain ⟨c,hc,C,hC,A,hA,he⟩ := control hd hu
  obtain ⟨B,hb⟩ := bounds hd T
  obtain ⟨χ,K,hg⟩ := mask_exists
  obtain ⟨R,hR,ht⟩ := moment_bound (U := U) hd hc hC
  have hl := loss_pos hA hb.pos hC hg.pos
  refine ⟨_,mul_pos hl hR,?_⟩
  filter_upwards [he] with h p a ha φ hm
  refine (p.integral hb hg ha hm).trans (add_le_add le_rfl ?_)
  rw [mul_right_comm _ R]
  exact mul_le_mul_of_nonneg_left (ht h p.toLower a ((le_abs_self _).trans ha) φ hm)
    (by positivity)

lemma speed_upper (hd : Geometry d) (hu : Reference v d D U) :
    ∃ M > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ a, |a| ≤ 1 → ∀ φ, Mode d h (U h) a φ →
      speedForm d U h φ ≤ M := by
  obtain ⟨c,hc,C,hC,A,hA,he⟩ := control hd hu
  refine ⟨2*(C+1)+C*((C+1)/c),by positivity,?_⟩
  filter_upwards [he] with h p a ha φ hm
  obtain ⟨hg,hw⟩ := p.estimates ((le_abs_self _).trans ha) hm
  obtain ⟨hi,he⟩ := speed_value p.toLower p.reg hm
  have hj : Integrable (fun x => 2*h^2 * ‖gradient φ x‖^2) (volume.restrict d.Ω) :=
    (int hd ((grad hm.1).norm.pow 2)).const_mul _
  have hk : Integrable (fun x => C * (weight d h x * φ x^2)) (volume.restrict d.Ω) :=
    (int hd ((weight_cont hd h).mul ((cont hm.1).pow 2))).const_mul _
  have ht : Integrable (fun x => 2*h^2 * ‖gradient φ x‖^2 + C * (weight d h x * φ x^2))
      (volume.restrict d.Ω) := hj.add hk
  rw [he]
  refine (setIntegral_mono_on hi ht hd.isOpen.measurableSet ?_).trans ?_
  · intro x hx
    rw [speedDensity,← mul_assoc C]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans
        (p.high _ (subset_closure hx)))) (sq_nonneg _))
  rw [integral_add hj hk,integral_const_mul,integral_const_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left hg zero_le_two)
    (mul_le_mul_of_nonneg_left ((le_div_iff₀' hc).mpr hw) hC.le)

end Corner.Virial
