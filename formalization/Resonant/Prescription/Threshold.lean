module
public import Corner.Pulses
public import Resonant.Locality.Isolated

@[expose] public noncomputable section
namespace Corner.Prescription
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c ρ r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}

open Physical Folds Reduce Crossing Away Isolate Locality
variable {E₁ E₂ : Base N} {u w₁ w₂ : Field N} {H₀ : ℕ → ℝ} {C : ℝ}
  {A₀ : Past N} {W : Refs N} {Y : Set (Field N)} {γ : ℝ} {I : ℕ → ℕ}

lemma at_of_regular (E₁ : Base N) (hH : 0 < H) (hr : RegularReferenceAt E₁.d U H) :
    At E₁ U H := by
  refine ⟨hH,⟨fun x hx => ?_,hr.1⟩,hr.2⟩
  exact ((hr.2 x hx).comp (f := fun x => (H,x)) x
    (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)

lemma compare_lift (A : Resolution E₁ H u) (A' : Resolution E₁ H w₁)
    (hr : 0 ≤ r) (he : SupLE E₁.d (w₁-u) (H*r)) (i : ℕ) :
    |A'.val i - A.val i| ≤ 2*r := by
  let z := H⁻¹ • (A'.base - A.base)
  have hp := A.pos
  have ht : A'.base = A.base + H • z := by simp [z,smul_inv_smul₀ hp.ne']
  refine (RankOne.lifted_distance ht i).trans (mul_le_mul_of_nonneg_left ?_ two_pos.le)
  rw [show z = _ • _ from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
    inv_mul_le_iff₀ hp]
  refine (ContinuousMap.norm_le _ (mul_nonneg hp.le hr)).mpr fun x => ?_
  rw [ContinuousMap.sub_apply,← A.base_eq x,← A'.base_eq x,Real.norm_eq_abs]
  exact he _ x.2

lemma near_cut (ha : 0 < a) (hc : 0 ≤ c) (hx : |x| < a/8 ∨ a ≤ |x|)
    (hy : min x y ≤ c → |x-y| ≤ a/8) (hz : |z-y| ≤ 2*(a/16)) :
    (x < -(a/2) ↔ z < -(a/2)) := by
  have he (h : min x y ≤ c) : |x-z| ≤ a/4 := by
    have h' := abs_sub_le x y z
    rw [abs_sub_comm y z] at h'
    linarith only [hy h,h',hz]
  constructor
  · intro h
    have ht := abs_le.mp (he (min_le_of_left_le (by linarith)))
    rcases hx with hh|hh
    · linarith [(abs_lt.mp hh).1]
    rcases le_abs.mp hh with _|_ <;> linarith
  intro h
  have ht := abs_le.mp (he (min_le_of_right_le (by linarith [(abs_le.mp hz).1])))
  rcases hx with hh|hh
  · linarith [(abs_lt.mp hh).1]
  rcases le_abs.mp hh with _|_ <;> linarith


theorem match_count (A : Resolution E₁ H u) (B : Resolution E₂ H w₁)
    (C : Resolution E₂ H w₂) (ha : 0 < a) (hc : 0 ≤ c)
    (hg : ∀ b, Level E₁.d H u b → |b| < a/8 ∨ a ≤ |b|)
    (hl : LowClose E₁.d E₂.d H u w₁ c (a/8))
    (he : SupLE E₂.d (w₂-w₁) (H*(a/16))) (hn : Count E₁.d H u (Iio (-(a/2))) n) :
    Count E₂.d H w₂ (Iio (-(a/2))) n := by
  have hv : A.val ⁻¹' Iio (-(a/2)) = C.val ⁻¹' Iio (-(a/2)) := by
    ext i
    obtain ⟨x,y,hx,hy,h⟩ := hl (i+1) (Nat.succ_pos _)
    rw [ordered_unique hx (order A i),ordered_unique hy (order B i)] at h
    exact near_cut ha hc (hg _ (order A i).1) h (compare_lift B C (by positivity) he i)
  have hn' := IsGreatest.unique hn (A.count bddAbove_Iio)
  rw [hn',hv]
  exact C.count bddAbove_Iio

lemma stable_indices (hv : Calibrated v) (hd : Geometry d)
    (hl : Label d D) (hu : Reference v d D U) (hw : Reference v d D V)
    (hi : Isolated d U H₀ L γ 2) :
    ∃ I : ℕ → ℕ, ∀ᶠ i in atTop, let h := H₀ i
      Count d h (U h) (Iio (-(h^L))) (I i) ∧
      Count d h (V h) (Iio (-(h^L/2))) (I i) ∧
      ∀ b, Level d h (V h) b → |b| < h^L/8 ∨ h^L ≤ |b| := by
  let E₁ : Base N := ⟨d,hd⟩
  have hx : Linked v E₁.d E₁.d D U V :=
    ⟨hd,hd,hl,hl,fun _ _ _ => rfl,fun _ _ _ => rfl,hu,hw⟩
  obtain ⟨a,ha,hb⟩ := hx.bridge (B := E₁) (B' := E₁) hv
  obtain ⟨I,b,Y,hf,ht⟩ := anchors E₁ hu.1 hi
  obtain ⟨he,hg⟩ := hb.carry ha hi.1 hi.2.1 hf ht
  refine ⟨I,?_⟩
  filter_upwards [ht,hg,small (flat_centers hi.1 he) L
    (show (0:ℝ) < 1/8 by norm_num)] with i h₁ h₂ h₃
  have hp := Real.rpow_pos_of_pos (hi.1.1 i) L
  rw [Real.norm_eq_abs] at h₃
  change |level E₁ V (I i) (H₀ i)| < 1/8 * H₀ i^L at h₃
  have hm : Margin E₁ V (H₀ i) (I i) (H₀ i^L) :=
    ⟨h₂.1.reg,hp,by linarith,fun j hj => by linarith [h₂.2.1 _ hj]⟩
  refine ⟨h₁.count,hm.below,fun x hx => ?_⟩
  obtain ⟨j,rfl⟩ := hm.reg.occurs hx
  by_cases hj : j = I i
  · exact Or.inl (hj.symm ▸ hm.center)
  exact Or.inr (by linarith [h₂.2.1 _ hj])

end Corner.Prescription
