module
public import Resonant.SmallRoot.Zero

@[expose] public noncomputable section
namespace Corner.SmallRoot
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open CenterRank (single)
open BandRank (Slice box)
open BlockDegree (Ready Narrow Enough)
open Away (Regime)
open Centers (admissible)
variable {k n m j p : ℕ} {x y : E k} {a b c h t ε K J T S δ ρ C : ℝ}
  {v : Normal} {M : Cylinder} {A : Set ℝ} {L : Levels} {ψ : Traveling} {σ : Bool}
  {e : Fin k → Packet 1} {u w z : Packet 1} {l : ℤ} {f g : Wave} {α β : ℂ}
  {ι : Type} {R : Regime ι} {Z : ℕ → ℝ}

def Angular (v : Normal) (M : Cylinder) (L : Levels) :=
  ∀ R : Regime ℝ, R.l.NeBot → SlowScale.Decides R → ∀ T, Narrow R v M T →
    ∀ K : ℝ, ∀ᶠ i in R.l, ∀ n m σ, 0 < m → |L (R.h i) n m σ| ≤ R.h i ^ T →
      (∃ u, MMode v (single M) (R.h i) (L (R.h i) n m σ) u) →
        Ready v M (R.h i) (box (R.h i) T) (R.h i ^ K)

lemma enough (hv : Calibrated v) (hM : ModelSmooth M) (hw : Waves v M L ψ)
    (hs : MeanWindow.Separate v M) (ho : OnePair v M L ψ) (hd : Oscillates M L ψ)
    (hg : M.toroidal = true → Angular v M L) : Enough v M := by
  intro R hn hdec T hT K
  have ht : ∀ᶠ i in R.l, M.toroidal = true → ∀ n m σ, 0 < m →
      |L (R.h i) n m σ| ≤ R.h i ^ T →
      (∃ u, MMode v (single M) (R.h i) (L (R.h i) n m σ) u) →
      Ready v M (R.h i) (box (R.h i) T) (R.h i ^ K) := by
    by_cases h : M.toroidal = true
    · exact (hg h R hn hdec T hT K).mono fun i hi _ => hi
    exact Eventually.of_forall fun i he => (h he).elim
  filter_upwards [FieldEnergy.systems (𝓜 := single M) hv (fun _ => hM) R, R.pos,
    R.down.eventually (Azimuth.exact_levels hv hM hw.1),
    R.down.eventually (zero hv hM hw hs ho hd hT.large K),hT.flat (T+1),ht]
    with i hi hp he h₀ hf hu
  by_cases h : ∃ a ∈ box (R.h i) T, ∃ u, MMode v (single M) (R.h i) a u
  · obtain ⟨a,ha,u,hm⟩ := h
    obtain ⟨j,m,_,had,f,he'⟩ := PacketSpace.hit hi.some hm
    obtain ⟨n,σ,rfl⟩ := he.covers _ _ _ he'
    rcases Nat.eq_zero_or_pos m.natAbs with ht|ht
    · rw [ht] at ha hm
      exact h₀ n σ (hf _ _ hm (abs_le.mpr ha))
    exact hu (had.resolve_right ht.ne') _ _ σ ht (abs_le.mpr ha) ⟨u,hm⟩
  exact BlockDegree.empty hi.some hp (abs_le.mp (by rw [abs_zero]; positivity))
    (Real.rpow_nonneg hp.le _) (fun a ha u hu => h ⟨a,ha,u,hu⟩)

variable {d : Data 2} {D : Set (E 2)} {c₀ : ℝ} {W : Scale} {B : RaySeries.Terms}

lemma curve_oscillates (hv : Calibrated v) (hd : Geometry d) (hD : Label d D)
    (hm : PlaneModel v d D M) (H : WaveGram.Approximation v M W L ψ c C B) :
    Oscillates M L ψ := by
  intro K
  obtain ⟨j,hj⟩ := exists_nat_gt K
  obtain ⟨b,hb,he⟩ := CubicDecay.oscillation hv hd hD hm H j
  filter_upwards [he,CubicDecay.absorb b hj,Azimuth.small_pow (k:=9) (by decide) H.ready.small]
    with h hi ht hc n σ ha α hα
  exact (hi n (Quartic.zero_near (ha.trans hc.le)) α hα).trans ht

theorem curve (hv : Calibrated v) (hd : Geometry d) (hD : Label d D)
    (hm : PlaneModel v d D M) :
    ∃ L ψ, Waves v M L ψ ∧ MeanWindow.Separate v M ∧ Enough v M := by
  obtain ⟨L,hl⟩ := Azimuth.exists_levels hv hm.1
  obtain ⟨W,ψ,c,C,B,H⟩ := WaveGram.plane hv hd hD hm hl
  have hw := H.complete hm.2.1 hl (SupWave.expansion hv hd hD hm H)
  have hf : M.toroidal = true → False := fun ht => by simp [hm.2.1] at ht
  have hs : MeanWindow.Separate v M := fun ht => (hf ht).elim
  exact ⟨L,ψ,hw,hs,enough hv hm.1 hw hs (Carrier.curve_pair hv hd hD hm hw)
    (curve_oscillates hv hd hD hm H) fun ht => (hf ht).elim⟩

end Corner.SmallRoot
