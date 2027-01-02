module
public import Resonant.Outside.Upper

/-! The physical quadratic form on classical tests, and the
pointwise consequence of a negative mode. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {c C : ℝ} {U : Field N}
variable {x y : E N} {K R : ℝ}
variable {f g : Field N} {l : ℝ} {W : Family N}

lemma atSolution (hd : Geometry d) (hu : Solves d h u) : Setup d (fun _ => u) h 1 1 :=
  ⟨hd,hu.1,hu.2.1.1,fun _ _ => contDiffAt_const,fun _ _ => one_pos,one_pos⟩

lemma linear_int (p : Setup d W h 1 1) (z : Space p.geom) (hz : Represents z (fieldJet v)) :
    Integrable (fun x => h^2*⟪gradient v x,gradient v x⟫ + Z d W h x * v x * v x)
      (volume.restrict d.Ω) :=
  ((int_inner (d := d) hz.sobolev.2.1 hz.sobolev.2.1).const_mul _).add
    (p.int_pot hz.sobolev.1 hz.sobolev.1)

lemma linear_classical (p : Setup d W h 1 1) (z : Space p.geom) (hv : ClassicalField d v)
    (hz : Represents z (fieldJet v)) :
    h*p.Q z z = ∫ x in d.Ω, Lin d h (W h) v x * v x := by
  have hg := green p.geom hv hz.sobolev
  rw [p.Q_integral hz hz,← integral_const_mul,← sub_zero (∫ x in d.Ω,
    h * (h^2 * ⟪(fieldJet v).grad x,(fieldJet v).grad x⟫ +
      Z d W h x * (fieldJet v).val x * (fieldJet v).val x))]
  calc
    _ = (∫ x in d.Ω, h * (h^2 * ⟪gradient v x,gradient v x⟫ + Z d W h x * v x * v x)) -
        ∫ x in d.Ω, h^3*(Lap v x * v x + ⟪gradient v x,gradient v x⟫) := by
      erw [integral_const_mul (h^3),hg,mul_zero]
      rfl
    _ = _ := by
      erw [← integral_sub ((linear_int p z hz).const_mul h)
        ((int_green p.geom hv.1 hz.sobolev).const_mul (h^3))]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [fieldJet,Lin,Z]
      have hh := p.pos
      field_simp
      ring

lemma mode_energy (hd : Geometry d) (hu : Solves d h u) (hm : Mode d h u l v) :
    ∃ z : Space hd, Represents z (fieldJet v) ∧ z ≠ 0 ∧ (atSolution hd hu).Q z z = l := by
  let p := atSolution hd hu
  obtain ⟨z,hz⟩ := Physical.classical hd (f := v) fun _ hx => (hm.1.1 _ hx).of_le (by decide)
  have hw : WMode d (fun _ => u) 1 1 h l v := mode_iff.mp hm
  have he := forward hd hu.1 p.sm p.bp hw
  obtain ⟨hn,heq⟩ := (p.weak_iff hz).mp he
  refine ⟨z,hz,?_,?_⟩
  · intro h
    rw [h,map_zero,inner_zero_right] at hn
    exact zero_ne_one hn
  · have h := heq z
    rw [hn,Pi.one_apply,one_mul,mul_one] at h
    exact h

lemma point_negative (hd : Geometry d) (hu : Solves d h u) (hc : Count d h u (Iio 0) 1) :
    ∃ x ∈ d.Ω, u x < d.p x := by
  obtain ⟨ls,w,hw,_⟩ := hc.1
  have hl : ls 0 < 0 := (hw 0).1
  have hm := (hw 0).2
  let p := atSolution hd hu
  obtain ⟨z,hz,_,hy⟩ := mode_energy hd hu hm
  by_contra! h
  apply hl.not_ge
  rw [← hy,p.Q_integral hz hz]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
  simp only [fieldJet,Z,real_inner_self_eq_norm_sq,mul_assoc]
  exact add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (mul_nonneg (div_nonneg (mul_nonneg two_pos.le (sub_nonneg.mpr (h x hx))) hu.1.le)
      (mul_self_nonneg _))

lemma semi_form (hd : Geometry d) (hu : Solves d h u) (hs : Semistable d h u)
    (z : Space hd) : 0 ≤ (atSolution hd hu).Q z z := by
  obtain ⟨l,hl,hp⟩ := hs
  obtain ⟨A⟩ := expansion (atSolution hd hu)
  obtain ⟨e,he,hv⟩ := A.realize
  have h := ordered_unique hl (A.ordered he (A.ortho_fields hv) 0)
  by_contra! hz
  exact (first_neg A hz).not_ge (hp.trans_eq h)

lemma Upper.form_apply (s : Upper d h c C U) (z : Space hd) :
    h*(atSolution hd s.solves).Q z z = (s.op hd).form z z := by
  let p := atSolution hd s.solves
  have he := p.pot_ae (rep z) (rep z)
  change ⟪_,_⟫ = ∫ x in d.Ω, Z _ _ _ x * W1p.value z x * W1p.value z x at he
  rw [← J_val (hd := hd) z] at he
  change h * p.Q z z = _
  rw [p.Q_apply,he,(s.op hd).eval,mul_add,← integral_const_mul]
  congr 1
  · change h * (h ^ 2 * _) = h^3 * _
    ring
  apply integral_congr_ae
  filter_upwards with x
  change h*(2*(U x-d.p x)/h * J hd z x * J hd z x) =
    2*(U x-d.p x)*J hd z x*J hd z x
  have := s.pos
  field_simp

end Corner.Outside
