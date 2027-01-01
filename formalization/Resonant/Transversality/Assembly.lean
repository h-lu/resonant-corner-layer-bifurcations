module
public import Resonant.Transversality.Windows
public import Resonant.Means.Diagrams

@[expose] public noncomputable section
namespace Corner.Transversality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {B : Base N} {x y : E N} {D K U : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b k h r s t R C ε : ℝ} {u v w z : X B} {H : ℕ → ℝ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {π : Z →L[ℝ] X B} {c : Z}


variable {v₀ : Normal} {F : Family N} {L A : ℝ} {m : Line} {W : ℝ → ℝ → Field N}

def returns (d : Data N) (D : Set (E N)) (H : ℕ → ℝ) (C : ℝ) (M : ℕ) (s : ℝ) :=
  (∃ᶠ i in atTop, ∀ n m W, Branches d D C M 0 (H i) (H i^s) n m W → Two m (H i^s)) ∧
  ∃ᶠ i in atTop, ∀ n m W, Branches d D C M 0 (H i) (H i^s) n m W → 0 < m 0

lemma two_of_nonsingular (hb : Branches d D C M 0 h r n m W)
    (he : ∀ t : ℝ, |t| ≤ r → ∀ f, Layer d D C M 0 (timeH h t) f → Regular d (timeH h t) f) :
    Two m r := by
  intro t ht
  by_contra! hn
  obtain ⟨a,ha,hz⟩ := intermediate_value_Icc' (abs_le.mp ht).2
    (show ContinuousOn m (Icc t r) from fun a ha => (hb.2.1 a (abs_le.mpr
      ⟨(abs_le.mp ht).1.trans ha.1,ha.2⟩)).1.continuousAt.continuousWithinAt)
    (show (0:ℝ) ∈ Icc (m r) (m t) from ⟨hb.2.2.2.1.le,hn⟩)
  have h' := abs_le.mpr ⟨(abs_le.mp ht).1.trans ha.1,ha.2⟩
  have h₀ : (0:ℝ)^2 = -m a := by rw [hz,neg_zero]; norm_num
  exact he a h' _ ((hb.2.1 a h').2.2.1.1 _ h₀) (singular ((hb.2.1 a h').2.2.2 _ h₀))

lemma positive_of_empty (hb : Branches d D C M 0 h r n m W) (hr : 0 ≤ r)
    (he : ¬ ∃ f, Layer d D C M 0 h f) : 0 < m 0 := by
  by_contra! hn
  have hl := (hb.2.1 0 (by rwa [abs_zero])).2.2.1.1 _ (Real.sq_sqrt (neg_nonneg.mpr hn))
  rw [Isolate.time_zero] at hl
  exact he ⟨_,hl⟩

theorem typical (hd : Geometry d) (hv : Calibrated v₀) (hD : Label d D) (hne : D.Nonempty)
    (hF : Reference v₀ d D F) (hi : Isolated d F H L A 2) (hr : r ∈ Ioo 0 d.r₀)
    (he : ∀ᶠ M : ℕ in atTop, ∀ᶠ C : ℝ in atTop, ∀ᶠ s : ℝ in atTop,
      Generic d (CollarMeans d D r) fun p => returns (d.mean p) D H C M s) :
    Typical d D F H L r := by
  obtain ⟨M,hM,h₁,h₂⟩ := ((eventually_ge_atTop 2).and
    ((Means.common_diagrams hd hv hD hF hi).and he)).exists
  obtain ⟨C,hC,h₁,h₂⟩ := ((eventually_gt_atTop 0).and (h₁.and h₂)).exists
  obtain ⟨s,hs,h₁,h₂⟩ := (tendsto_natCast_atTop_atTop.eventually
    ((eventually_gt_atTop 1).and (h₁.and h₂))).exists
  have hs' : 0 < s := by exact_mod_cast zero_lt_one.trans hs
  refine ⟨M,hM,C,hC,s,hs',mono (both
    (generic_windows hd hD hne hr hi.1 hs C M) h₂) ?_⟩
  rintro p hp ⟨h₃,h₄,h₅⟩
  obtain ⟨hj,hw⟩ := h₁ _ hr.2 p hp
  obtain ⟨m,hm⟩ := Away.select_eventually hw
  obtain ⟨W,hW⟩ := Away.select_eventually hm
  obtain ⟨n,hn⟩ := Away.select_eventually hW
  refine ⟨hj,m,W,n,?_,?_,?_⟩
  · simp only [← Real.rpow_natCast (H _) s]
    filter_upwards [hn,h₃] with i h h'
    exact ⟨h.1,h.2,h'.2 _ _ _ h.2,h'.1⟩
  · simp only [← Real.rpow_natCast (H _) s]
    exact (h₄.and_eventually hn).mono fun i h => h.1 _ _ _ h.2.2
  exact (h₅.and_eventually hn).mono fun i h => h.1 _ _ _ h.2.2

end Corner.Transversality
