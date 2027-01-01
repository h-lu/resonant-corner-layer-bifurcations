module
public import Resonant.BandRank.Rank
public import Resonant.StaticRoot.Band
public import Resonant.SlowScale.Dichotomy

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

structure Models (v : Normal) (M : Fin r → Cylinder)
    (L : Fin r → Levels) (ψ : Fin r → Traveling) : Prop where
  cal : Calibrated v
  smooth : ∀ l, ModelSmooth (M l)
  waves : ∀ l, Waves v (M l) (L l) (ψ l)
  separate : ∀ l, MeanWindow.Separate v (M l)

lemma Models.all (H : Models v M L₀ ψ₀) (R : Regime ι) :
    ∀ᶠ i in R.l, Nonempty (Packets.System v M (R.h i)) ∧
      ∃ q : Fin r → ℕ, ∀ l, Slice v (M l) (R.h i) (q l) := by
  have hh : ∀ᶠ i in R.l, ∀ l, ∃ m, Slice v (M l) (R.h i) m :=
    eventually_all.mpr fun l => R.down.eventually (slices (H.waves l) (H.separate l))
  filter_upwards [FieldEnergy.systems H.cal H.smooth R,hh] with i hi ht
  exact ⟨hi,Classical.skolem.mp ht⟩

def box (h T : ℝ) := Icc (-(h^T)) (h^T)

lemma same (P : Packets.System v M h) {A' : Set ℝ} (hs : A' ⊆ A)
    (ha : MCount v M h A k) (hb : MCount v M h A' k)
    (hm : MMode v M h a u) (hi : a ∈ A) : a ∈ A' := by
  by_contra he
  obtain ⟨d,e,hf,ho⟩ := hb.1
  apply PacketFrame.augment P.S (fun j => ⟨hs (hf j).1,(hf j).2⟩) ho hi hm _ ha
  exact fun j => PacketFrame.orthogonal P (hf j).2 hm (fun h => he (h ▸ (hf j).1))

lemma fixed (hd : Decides R) [R.l.NeBot] {Q : ι → ℕ → Prop}
    (hs : ∀ᶠ i in R.l, ∃ n ≤ k, Q i n) : ∃ n ≤ k, ∀ᶠ i in R.l, Q i n := by
  by_contra! h
  have hh : ∀ᶠ i in R.l, ∀ n : Fin (k+1), ¬ Q i n :=
    eventually_all.mpr fun n => (hd _).resolve_left (not_eventually.mpr (h n (by omega)))
  obtain ⟨i,⟨n,hn,he⟩,hi⟩ := (hs.and hh).exists
  exact hi ⟨n,by omega⟩ he

def RankAt (R : Regime ι) (v : Normal) (M : Fin r → Cylinder) (T : ℝ) (k : ℕ) :=
  ∀ᶠ i in R.l, MCount v M (R.h i) (box (R.h i) T) k

lemma Models.rank (H : Models v M L₀ ψ₀) (hd : Decides R) [R.l.NeBot] (ht : 10 ≤ T) :
    ∃ k ≤ 4*r, RankAt R v M T k := by
  apply fixed hd
  filter_upwards [H.all R,R.scale] with i hi hp
  obtain ⟨⟨P⟩,q,hq⟩ := hi
  apply count P hq
  intro a ha
  rw [← Real.rpow_natCast]
  exact (abs_le.mpr ha).trans (Real.rpow_le_rpow_of_exponent_ge hp.1 hp.2 (by norm_num; linarith))

structure Minimum (R : Regime ι) (v : Normal) (M : Fin r → Cylinder) (T : ℝ) (k : ℕ) :
    Prop where
  large : 10 ≤ T
  rank : RankAt R v M T k
  flat : ∀ K : ℝ, ∀ᶠ i in R.l, ∀ a u, MMode v M (R.h i) a u → |a| ≤ R.h i ^ T →
    |a| ≤ R.h i ^ K

lemma minimum (H : Models v M L₀ ψ₀) (hd : Decides R) [R.l.NeBot] :
    ∃ T k, Minimum R v M T k := by
  have he : ∃ k, ∃ T ≥ 10, RankAt R v M T k := by
    obtain ⟨k,_,hk⟩ := H.rank hd (le_refl 10)
    exact ⟨k,10,le_rfl,hk⟩
  obtain ⟨T,hT,hr⟩ := Nat.find_spec he
  refine ⟨T,Nat.find he,hT,hr,fun K => ?_⟩
  obtain ⟨j,_,hj⟩ := H.rank hd (hT.trans (le_max_left T K))
  have hmin := Nat.find_min' he (m := j) ⟨_,hT.trans (le_max_left T K),hj⟩
  filter_upwards [R.scale,H.all R,hr,hj] with i hi he' hu hv a u hm ha
  have hs : box (R.h i) (max T K) ⊆ box (R.h i) T := by
    have hh := Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 (le_max_left T K)
    exact Icc_subset_Icc (neg_le_neg hh) hh
  obtain ⟨l,e,hf,ho⟩ := hv.1
  have eq : j = Nat.find he := le_antisymm (hu.2
    ⟨l,e,fun j => ⟨hs (hf j).1,(hf j).2⟩,ho⟩) hmin
  rw [eq] at hv
  exact (abs_le.mpr (same he'.1.some hs hu hv hm (abs_le.mp ha))).trans
    (Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2 (le_max_right T K))

end Corner.BandRank
