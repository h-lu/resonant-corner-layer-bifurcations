module
public import Resonant.SpinZero.Slow

@[expose] public noncomputable section
namespace Corner.SpinZero
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open Away (Regime)
open CubicDecay
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {h t a b c ε C K T δ : ℝ} {n m j : ℕ} {σ : Bool}
  {ι : Type} {R : Regime ι} {N : ι → ℕ}
open BandRank (box)
open BlockDegree (Narrow Ready Enough)
open CenterRank (single)
variable {J : ι → ℕ}

structure Hit (R : Regime ι) (L : Levels) (N J : ι → ℕ) : Prop where
  high : ∀ᶠ i in R.l, 0 < J i ∧ High (R.h i/2) (N i)
  flat : ∀ K : ℝ, ∀ᶠ i in R.l, ∀ σ, |L (R.h i) (N i) (J i) σ| ≤ R.h i ^ K

lemma Hit.active (H : Hit R L N J) : ∀ᶠ i in R.l, 0 < J i ∧ High (R.h i) (N i) := by
  filter_upwards [H.high,R.pos] with i hi hp
  exact ⟨hi.1,(Real.rpow_le_rpow_of_nonpos (half_pos hp)
    (half_le_self hp.le) (by norm_num : (-1/3:ℝ) ≤ 0)).trans hi.2⟩

lemma Hit.selected (H : Hit R L N J) (hv : Calibrated v) (hm : ModelSmooth M)
    (ht : M.toroidal = true) (hw : Waves v M L ψ) (hs : SeparateDegrees v M)
    (hT : 10 ≤ T) :
    ∀ᶠ i in R.l, CenterRank.Selected v M L ψ (R.h i) (N i) (J i) (box (R.h i) T) := by
  filter_upwards [H.active,H.flat (T+1), R.down.eventually
    (SmallRoot.pairs hv hm hw (fun _ => hs) hT)] with i hi he hh
  exact hh _ _ false (.inl ht) hi.2 (he _)

def HighReady (v : Normal) (M : Cylinder) (L : Levels) :=
  ∀ {ι : Type} (R : Regime ι) [R.l.NeBot] (N J : ι → ℕ), Hit R L N J → ∀ T, 10 ≤ T →
    ∀ K : ℝ, ∀ᶠ i in R.l, Ready v M (R.h i) (box (R.h i) T) (R.h i ^ K)

structure SampleAt (R : Regime ι) (v : Normal) (M : Cylinder) (L : Levels) (T : ℝ) where
  i : ι
  n : ℕ
  m : ℕ
  σ : Bool
  pos : 0 < m
  high : High (R.h i/2) n
  mem : |L (R.h i) n m σ| ≤ R.h i ^ T
  mode : ∃ u, MMode v (single M) (R.h i) (L (R.h i) n m σ) u

def samples (R : Regime ι) (v : Normal) (M : Cylinder) (L : Levels) (T : ℝ) :
    Regime (SampleAt R v M L T) :=
  ⟨comap SampleAt.i R.l,fun j => R.h j.i,R.down.comp tendsto_comap⟩

lemma hits (ht : M.toroidal = true) (hw : Waves v M L ψ) (hT : Narrow R v M T) :
    Hit (samples R v M L T) L SampleAt.n SampleAt.m := by
  let D := samples R v M L T
  have he : Tendsto SampleAt.i D.l R.l := tendsto_comap
  have hh : ∀ᶠ i in D.l, High (R.h i.i) i.n := by
    filter_upwards [D.pos] with i hp
    exact (Real.rpow_le_rpow_of_nonpos (half_pos hp) (half_le_self hp.le)
      (by norm_num : (-1/3:ℝ) ≤ 0)).trans i.high
  refine ⟨Eventually.of_forall fun i => ⟨i.pos,i.high⟩,?_⟩
  intro K
  let A := max K 10
  filter_upwards [D.down.eventually (SmallRoot.include_both (M := M) hw (le_max_right K 10)),
    he.eventually (hT.flat (A+1)), hh,D.scale] with i hb hf hi hp σ
  obtain ⟨u,hu⟩ := i.mode
  exact (abs_le.mpr (hb _ _ i.σ (.inl ht) hi (hf _ _ hu i.mem) σ)).trans
    (Real.rpow_le_rpow_of_exponent_ge hp.1 hp.2 (le_max_left K 10))

lemma angular (hv : Calibrated v) (hm : ModelSmooth M) (ht : M.toroidal = true)
    (hw : Waves v M L ψ) (hs : SeparateDegrees v M) (hp : SlowSpan.Positive v M)
    (hh : HighReady v M L) : SmallRoot.Angular v M L := by
  intro R _ _ T hT K
  let D := samples R v M L T
  have he : ∀ᶠ i in D.l, Ready v M (D.h i) (box (D.h i) T) (D.h i ^ K) := by
    rcases D.l.eq_or_neBot with h|h
    · rw [h]; exact eventually_bot
    exact hh D _ _ (hits ht hw hT) T hT.large K
  filter_upwards [eventually_comap.mp he, R.down.eventually (low hv hm ht hw hs hp),R.scale]
    with i hi hl hs' n m σ hm' ha hu
  by_cases hz : (n:ℝ) ≤ (R.h i/2)^(-1/3:ℝ)
  · have h₉ := SmallRoot.power hs' hT.large
    exact hl _ _ σ hm' hz (ha.trans h₉) _ (abs_le.mp (by rw [abs_zero]; exact Real.rpow_nonneg hs'.1.le _))
      (fun a he' => (abs_le.mpr he').trans h₉) _ (Real.rpow_nonneg hs'.1.le _)
  exact hi ⟨i,n,m,σ,hm',(not_le.mp hz).le,ha,hu⟩ rfl

lemma enough (hv : Calibrated v) (hm : ModelSmooth M) (ht : M.toroidal = true)
    (hw : Waves v M L ψ) (hs : SeparateDegrees v M) (ho : OnePair v M L ψ)
    (hp : SlowSpan.Positive v M) (hh : HighReady v M L) : Enough v M :=
  SmallRoot.enough hv hm hw (fun _ => hs) ho (oscillates hv hm ht hw)
    (fun _ => angular hv hm ht hw hs hp hh)

end Corner.SpinZero
