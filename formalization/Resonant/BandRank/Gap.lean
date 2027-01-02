module
public import Resonant.BandRank.Minimum

@[expose] public noncomputable section
namespace Corner.BandRank
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open Module
variable {r k n j m i p : ℕ} {v : Normal} {M : Fin r → Cylinder} {Y : Cylinder}
  {L : Levels} {ψ : Traveling} {h a b c t ε K J T S δ : ℝ} {A : Set ℝ}
  {e : Fin k → Packet r} {u w y z : Packet r} {x : E k} {f g : Wave}
  {P : Packets.System v M h} {l : Fin r} {d : ℤ} {μ : ℂ}
open Centers (admissible)
open PacketSpace (band)
variable {q : Fin r → ℕ}
open Away
open SlowScale (Decides)
variable {ι : Type} {R : Regime ι} {L₀ : Fin r → Levels} {ψ₀ : Fin r → Traveling}

def left (R : Regime ι) (T : ℝ) := fun i => -(R.h i ^ T)
def right (R : Regime ι) (T : ℝ) := fun i => R.h i ^ T

lemma band_count {A' : Set ℝ} (hs : A' ⊆ A) (hc : MCount v M h A k)
    (hm : ∀ b u, MMode v M h b u → b ∈ A → b ∈ A') :
    MCount v M h A' k := by
  constructor
  · obtain ⟨d,e,he,ho⟩ := hc.1
    exact ⟨d,e,fun i => ⟨hm _ _ (he i).2 (he i).1,(he i).2⟩,ho⟩
  rintro j ⟨d,e,he,ho⟩
  exact hc.2 ⟨d,e,fun i => ⟨hs (he i).1,(he i).2⟩,ho⟩

lemma Minimum.deeper (H : Minimum R v M T k) (ht : T ≤ J) : Minimum R v M J k := by
  have he : ∀ᶠ i in R.l, R.h i ^ J ≤ R.h i ^ T :=
    R.scale.mono fun _ hi => Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 ht
  refine ⟨H.large.trans ht,?_,fun K => ?_⟩
  · filter_upwards [he,H.rank,H.flat J] with i hi hr hf
    exact band_count (Icc_subset_Icc (neg_le_neg hi) hi) hr
      (fun _ _ hm ha => abs_le.mp (hf _ _ hm (abs_le.mpr ha)))
  filter_upwards [he,H.flat K] with i hi hf a u hm ha using hf _ _ hm (ha.trans hi)

lemma gap (hb : 0 ≤ b) (he : a+a ≤ b) (ht : b+b ≤ c)
    (hs : |t| ≤ c → |t| ≤ a) :
    a ≤ |t - -b| ∧ a ≤ |t-b| := by
  rcases le_or_gt |t| c with hl|hl
  · have h := abs_le.mp (hs hl)
    exact ⟨le_trans (by linarith) (le_abs_self _), le_trans (by linarith) (neg_le_abs _)⟩
  rcases lt_abs.mp hl with hh|hh
  · exact ⟨le_trans (by linarith) (le_abs_self _), le_trans (by linarith) (le_abs_self _)⟩
  exact ⟨le_trans (by linarith) (neg_le_abs _), le_trans (by linarith) (neg_le_abs _)⟩

lemma Minimum.valid (H : Minimum R v M T k) (hs : 0 < S) :
    BandTransfer.Valid R v M S (T+1+1) k (left R (T+1)) (right R (T+1)) := by
  have ht : 0 < T+1 := by linarith [H.large]
  have step (J : ℝ) : ∀ᶠ i in R.l, R.h i ^ (J+1) + R.h i ^ (J+1) ≤ R.h i ^ J := by
    filter_upwards [RankOne.shrink_bound R (lt_add_one J) 2 zero_lt_one] with i hi
    linarith
  filter_upwards [R.pos,(R.rpow ht).eventually (gt_mem_nhds hs),
    (H.deeper (le_of_lt (lt_add_one _))).rank,step T,step (T+1),H.flat (T+1+1)]
    with i hp hi hr hh he hf
  have hb := Real.rpow_nonneg hp.le (T+1)
  exact ⟨neg_lt_neg hi,hi,neg_le_self hb,hr,fun t u hu => gap hb he hh (hf _ _ hu)⟩

lemma covers (R : Regime ι) (v : Normal) (M : Fin r → Cylinder) (T : ℝ) :
    ∀ᶠ i in R.l, Corner.Covers v M (R.h i) (left R T i) (right R T i) T :=
  Eventually.of_forall fun _ _ _ _ ha => abs_le.mp ha

def Required (R : Regime ι) (v : Normal) (M : Fin r → Cylinder) :=
  ∀ T k, Minimum R v M T k → ∃ d, StaticRoot.Good R v M (left R T) (right R T) k d

end Corner.BandRank
