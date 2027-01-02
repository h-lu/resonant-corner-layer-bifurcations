module
public import Resonant.LogTail.Exterior

@[expose] public noncomputable section
namespace Corner.LogTail
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster Away Isolate Locality
variable {N k n m : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {x y : E N}
    {f g u w φ : Field N} {U : Family N} {v : Normal} {β : Weight B}
    {a b c h r t s A C K L ε : ℝ} {ι : Type} {R : Regime ι}
    {Y : ι → Field N} {V : ι → X B} {ℓ : ι → ℝ}

open DirectTransfer
variable {G : ι → Field N}

def Eigen (R : Regime ι) (β : Weight B) (U : Family N) (L : ℝ)
    (ℓ : ι → ℝ) (Y : ι → Field N) (V : ι → X B) :=
  ∀ᶠ i in R.l, Crossing.At B U (R.h i) ∧ |ℓ i| ≤ L ∧
    WMode B.d U β.field (density N) (R.h i) (ℓ i) (Y i) ∧ Reduce.Realizes B (Y i) (V i)

lemma represent (E : Setting β U (density N))
    (h : ∀ᶠ i in R.l, |ℓ i| ≤ L ∧ WMode B.d U β.field (density N) (R.h i) (ℓ i) (Y i)) :
    ∃ (V : ι → X B) (G : ι → Field N), Eigen R β U L ℓ Y V ∧ (∀ᶠ i in R.l, Smooth B.d.closed (G i) ∧
      Reduce.Realizes B (G i) (V i)) := by
  have he : ∀ᶠ i in R.l, ∃ w g, Reduce.Realizes B (Y i) w ∧ Smooth B.d.closed g ∧
      Reduce.Realizes B g w := by
    filter_upwards [h,E.regular R] with i hi ht
    let w := res B (classical_cont hi.2.1)
    have hr : Reduce.Realizes B (Y i) w := fun _ => rfl
    obtain ⟨g,hg,_,hg'⟩ := StaticFrames.regular ht hi.2 hr
    exact ⟨w,g,hr,hg,hg'⟩
  obtain ⟨w,g,hw⟩ := ReverseTransfer.select₂ he
  refine ⟨w,g,?_,hw.mono fun _ hi => hi.2⟩
  filter_upwards [h,E.regular R,hw] with i hi ht hr
  exact ⟨ht,hi.1,hi.2,hr.1⟩

lemma Eigen.norm (H : Eigen R β U L ℓ Y V) :
    ∀ᶠ i in R.l, ‖embed β (V i)‖ = (scale N (R.h i))⁻¹ := by
  filter_upwards [H] with i ⟨ht,_,hm,hr⟩
  have he := hm.2.1
  rw [weighted_real β _ _ hr hr,← DirectTransfer.inner,real_inner_self_eq_norm_sq,
    ← scale_square N ht.pos,← mul_pow] at he
  have hp := scale_pos N ht.pos
  have h₁ := (sq_eq_one_iff.mp he).resolve_right (by
    linarith [mul_nonneg hp.le (norm_nonneg (embed β (V i)))])
  exact (inv_eq_of_mul_eq_one_right h₁).symm

lemma Eigen.jets (H : Eigen R β U L ℓ Y V) (E : Setting β U (density N)) (n : ℕ) :
    Jets R false n V := by
  have hl := constant_rate (S := L) (H.mono fun _ h => (Real.norm_eq_abs _).le.trans h.2.1)
  have hs : Cost R false (fun i => (scale N (R.h i))⁻¹) :=
    (E.factor_path (R := R) (τ := fun _ => 0) false tendsto_const_nhds 0).2.val
  apply elliptic E hl (Cost.of_le hs (H.norm.mono fun _ hi => hi.le.trans (Real.le_norm_self _)))
    (Mixed.zero_jets B R false)
  filter_upwards [H] with i ⟨ht,_,hm,hr⟩
  obtain ⟨A⟩ := Cluster.spectrum β ht.pos ht.field
  rw [zero_add,← A.ref_eq ht]
  exact A.eigen hm hr

def exterior (d : Data N) (D : Set (E N)) (c h : ℝ) :=
  d.closed \ strip d D (c*h*Rlog h)

lemma Eigen.flat (H : Eigen R β U L ℓ Y V) (E : Setting β U (density N))
    (hD : Label B.d D) (hs : Safe β U D L) (hc : 0 < c) :
    FlatOnSet R (fun i => exterior B.d D c (R.h i)) Y := by
  intro K
  obtain ⟨n,hn⟩ := times_power (H.jets E 0).value K
  filter_upwards [H,hn,R.down.eventually (hs.exterior hD hc n)] with i hi ht he x hx
  have hy : SupLE B.d (Y i) ‖V i‖ := by
    intro z hz
    rw [hi.2.2.2 ⟨z,hz⟩,← Real.norm_eq_abs]
    exact (V i).norm_coe_le_norm _
  rw [← Real.rpow_natCast] at ht
  exact (he hi.1 _ hi.2.1 _ hi.2.2.1 _ (norm_nonneg _) hy x hx.1 hx.2).trans ht

end Corner.LogTail
