module
public import Resonant.Isolate.Gain
public import Resonant.Isolate.Seed

@[expose] public noncomputable section
namespace Corner.Isolate
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 250000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing
variable {B : Base N} {f g φ ψ : Field N} {u v w p q : X B} {U F : Family N}
    {a b c k t ε : ℝ} {i j n : ℕ} {b₀ : Line} {V₀ : ℝ → X B}
open Away
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {z z' f₀ g₀ : ι → X B} {α β : ι → ℝ}
variable {flat : Bool} {Y W : Type} [NormedAddCommGroup Y] [NormedAddCommGroup W]

/-- Forced normalized resolvent equation. -/
def Forced (p u f : X B) := S B ((1-p)*u+f) = u

lemma acts_iff (hh : 0 < h) (u v f : X B) :
    Forced (pot (h^3) u) v f ↔ Acts h u v (h^2 • f) := by
  rw [Forced,Acts.iff_eq]
  have he : h^3 • ((1-pot (h^3) u)*v+f) =
      Folds.V (h^3) u*v + h • h^2 • f := by
    ext x
    simp only [ContinuousMap.smul_apply,ContinuousMap.add_apply,ContinuousMap.mul_apply,
      ContinuousMap.sub_apply,ContinuousMap.one_apply,V_apply,pot,mean_apply,smul_eq_mul]
    field_simp
  rw [← he,map_smul]
  exact ⟨fun h' => congrArg (fun w => h^3 • w) h'.symm,
    fun h' => smul_right_injective _ (pow_ne_zero 3 hh.ne') h'.symm⟩

lemma Forced.sub (hu : Forced p u v) (hw : Forced p w q) :
    Forced p (u-w) (v-q) := by
  rw [Forced,mul_sub,sub_add_sub_comm,map_sub,hu,hw]

lemma Forced.smul (hu : Forced p u v) (a : ℝ) :
    Forced p (a • u) (a • v) := by
  rw [Forced,mul_smul_comm,← smul_add,map_smul,hu]

lemma Forced.change (hu : Forced p u v) (q : X B) :
    Forced q u (v + (q-p)*u) := by
  rw [Forced,← show (1-p)*u+v = (1-q)*u+(v+(q-p)*u) by ring,hu]

lemma Forced.gain (hp : Cost R false f₀) (hg : Cost R flat g₀)
    (hz : Cost R flat (fun i => emb B (z i)))
    (he : ∀ᶠ i in R.l, Forced (f₀ i) (z i) (g₀ i)) : Cost R flat z :=
  gain_continuous ((Cost.const R 1).sub hp) hg hz (he.mono fun _ hi => Eq.symm hi)


lemma mult_cost (hf : Cost R flat α) (hz : Cost R false z) :
    Cost R flat (fun i => α i • z i) :=
  Cost.of_le (Rate.prod hz hf (Eventually.of_forall fun _ => norm_nonneg _))
    (Eventually.of_forall fun _ => (norm_smul _ _).trans_le (mul_comm ..).le)

lemma fixed_cost (hp : Cost R false f₀) (ha : Cost R false α)
    (he : ∀ᶠ i in R.l, Fixed (f₀ i) (α i) (z i) ∧ pair B (z i) (z i) = 1) :
    Cost R false z := by
  have hc := ((Cost.const R (1 : X B)).sub hp).add (mult_cost ha (Cost.const R (1:X B)))
  apply gain_continuous hc (Cost.zero R false)
  · exact Cost.of_le (Rate.const R zero_le_one) (he.mono fun _ hi => (pair_one hi.2).le)
  filter_upwards [he] with i hi
  rw [add_zero,add_mul,smul_mul_assoc,one_mul,hi.1]

lemma pot_cost (hs : Interval B U ε) (he : 0 < ε) (hw : Weights B.d U)
    (R : Regime ι) : Cost R false (fun i => potential B U (R.h i)) := by
  obtain ⟨_,_,C,hc,hb⟩ := hw
  have hh := (Cost.const R C).mul ((Cost.const R (1:ℝ)).add ((Cost.const R ‖gap B‖).mul
    (inv R)))
  refine Cost.of_le (hh.mul (inv_sq R)) ?_
  filter_upwards [R.down.eventually hb,R.down.eventually (Ioo_mem_nhdsGT he)] with i hi ht
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro x
  have hp := ht.1
  have hq : |B.d.q x| ≤ ‖gap B‖ :=
    (Real.norm_eq_abs _).symm.le.trans ((gap B).norm_coe_le_norm x)
  rw [← (hs _ ht).eval,Real.norm_eq_abs,scalarPot,abs_div,abs_of_pos (sq_pos_of_pos hp)]
  refine le_trans ?_ (le_abs_self _)
  simp only [← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans ((hi x x.2).2.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right hq hp.le)) hc.le))

lemma reduced_center (hi : Cost R true (fun i => level B U (I i) (R.h i))) :
    Cost R true (fun i => reduced B U (I i) (R.h i)) := by
  simpa only [reduced,div_eq_mul_inv] using hi.mul (inv_sq R)

end Corner.Isolate
