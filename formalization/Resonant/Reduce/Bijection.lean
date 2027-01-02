module
public import Resonant.Reduce.Lift

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v z p q : X B}
    {h a b c μ : ℝ} {U : Family N}

variable {A : Resolution B h (U h)} {ξ η : E k}
namespace Part
variable (T : Part A (Icc (-a) a) k) (ha : 0 < a)



variable {w : E k → Field N}
    (hp : Realizes B (residual B.d U h) p)
    (hs : ∀ ξ, ClassicalField B.d (w ξ)) (hw : ∀ ξ, Realizes B (w ξ) (T.branch p ξ ha))
    {M : ℕ} {C θ : ℝ}

include T ha hp hs hw

lemma kept_solves (ht : Retained B.d h (a/4) C M θ U w (T.reduced ha p) ξ) :
    Solves B.d h (lift U h (w ξ)) :=
  (compatible (A := A) hp (hs ξ) (hw ξ)).mpr
    (T.removes ha p ξ ht.1 ((hw ξ).norm_lt ht.2.1))

omit hs in
lemma bijection (hf : Member B.d C M θ h f)
    (hb : ∀ x ∈ B.d.closed, |diff U h f x| < a/4) :
    ∃! ξ, Retained B.d h (a/4) C M θ U w (T.reduced ha p) ξ ∧
      Same B.d f (lift U h (w ξ)) := by
  let g := diff U h f
  have hg := diff_classical hf.1 A.reg
  let v := res B (classical_cont hg)
  have hv : Realizes B g v := fun _ => rfl
  have hA := (compatible (A := A) hp hg hv).mp (diff_solves hf.1)
  obtain ⟨he,hG⟩ := T.lift_back ha hA (hv.norm_lt hb)
  let ξ := T.get v
  have hrep : Realizes B (w ξ) v := by rw [he]; exact hw ξ
  have heq := lift_same (hv.eq hrep) U h
  unfold g at heq
  rw [lift_diff _ A.pos] at heq
  refine ⟨ξ,⟨⟨hG,hrep.strict (hv.norm_lt hb),bounds_same B.ok heq hf.2⟩,heq⟩,?_⟩
  intro η hη
  have hd := diff_same hη.2 U h
  rw [diff_lift _ A.pos] at hd
  have he' : v = T.branch p η ha := by
    ext x
    exact (hv x).symm.trans ((hd x.2).trans (hw η x))
  exact (T.branch_get ha p η).symm.trans (congrArg T.get he'.symm)

end Part

lemma class_small {d : Data N} {v : Normal} {D : Set (E N)}
    (hd : Geometry d) (hv : Calibrated v) (hD : Label d D)
    (hU : Reference v d D U) {M : ℕ} {θ L : ℝ} (ho : Orders M θ) (C : ℝ)
    (hm : L < m₀ M θ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ f, Layer d D C M θ h f →
      ∀ x ∈ d.closed, |diff U h f x| < h^L/4 := by
  obtain ⟨K,hK,hk⟩ := Zoom.rate hd hv hD hU C ho
  have hh : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have ht := (Zoom.small_power hh (sub_pos.mpr hm)).const_mul K
  rw [mul_zero] at ht
  filter_upwards [hk,ht.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/4)),
    eventually_mem_nhdsWithin] with t hk he ht f hf x hx
  have hp : 0 < t := ht
  have hi : K*t^(m₀ M θ-L) < 1/4 := he
  rw [diff,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div,div_lt_iff₀ hp]
  apply (hk f hf.2.1 hf.2.2 x hx).trans_lt
  rw [show 1+m₀ M θ = 1+L+(m₀ M θ-L) by ring,Real.rpow_add hp,Real.rpow_add hp,Real.rpow_one]
  nlinarith [mul_lt_mul_of_pos_left hi (by positivity : 0 < t*t^L)]

lemma nearby_sign {d : Data N} {v : Normal} {D : Set (E N)}
    (hd : Geometry d) (hv : Calibrated v) (hD : Label d D)
    (hU : Reference v d D U) {L : ℝ} (hL : 0 < L) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ g, (∀ x ∈ d.closed, |g x| < h^L/4) →
      ProfileSign d D (lift U h g) := by
  filter_upwards [Zoom.close_sign hd hv hD hU hL,eventually_mem_nhdsWithin]
    with t ht hp g hg
  have hh : 0 < t := hp
  apply ht
  intro x hx
  rw [lift,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left,
    abs_mul,abs_of_pos hh,Real.rpow_add hh,Real.rpow_one]
  exact mul_le_mul_of_nonneg_left ((hg _ hx).le.trans (by linarith [Real.rpow_pos_of_pos hh L])) hh.le


end Corner.Reduce

