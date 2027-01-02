module
public import Resonant.StaticRoot.Lift

@[expose] public noncomputable section
namespace Corner.StaticRoot
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster Away Isolate
open JetEnergy BandTransfer Coverage
variable {N k n m r : ℕ} {B : Base N} {β : Weight B} {U : Family N}
  {v : Normal} {D : Set (E N)} {P : Feet N r} {M : Fin r → Cylinder}
  {a b c h t K L L₀ J T S d ε : ℝ} {I : Set ℝ} {x y : E k}
  {F G : E k → E k} {Φ : E k → ℝ} {e : Fin k → Packet r} {A : ChartData B k}
  {ι : Type} {R : Regime ι} {α θ δ : ι → ℝ} {S₀ : ι → Set ℝ}
  {A₀ : ι → ChartData B k} {e₀ : ι → Fin k → Packet r}

def Fits (v : Normal) (M : Fin r → Cylinder) (h : ℝ) (e : Fin k → Packet r)
    (d ε : ℝ) :=
  ∃ Φ, BallZero.Strong Φ (h ^ d) ∧
    ∀ x : E k, ‖x‖ ≤ 1 → ∀ j : ℕ → ℝ, ModelCoefficients v M h e x j →
      |j 2| ≤ ε ∧ |j 3| ≤ ε ∧ |j 4 - Φ x| ≤ ε

lemma estimate (hc : Present β U (density N) h I A)
    (he : EnergyError v B.d U M β.field h e A.chart ε)
    (hs : BallZero.Fourth Φ) (hε : 0 ≤ ε)
    (hj : ∀ x : E k, ‖x‖ ≤ 1 → ∀ j : ℕ → ℝ, ModelCoefficients v M h e x j →
      |j 2| ≤ ε ∧ |j 3| ≤ ε ∧ |j 4 - Φ x| ≤ ε)
    (hn : n ≤ 3) :
    ‖iteratedFDeriv ℝ n (A.chart.G 0 - gradient Φ) 0‖ ≤ 200000*ε := by
  rw [((RadialJet.on_chart hc hs.smooth).iteratedFDeriv ℝ n).eq_of_nhds]
  have ht : 0 ≤ 2 * ε := by positivity
  refine le_trans (RadialJet.estimate hc.smooth hs.smooth.contDiffAt (n := n)
    (by omega) ht (fun x hx => ?_)) ?_
  · rw [hs.along]
    obtain ⟨j,hJ,hb⟩ := he _ hx
    refine (abs_sub_le _ (j (n+1)) _).trans ?_
    rw [two_mul]
    refine add_le_add (hb _ (by omega)) ?_
    obtain ⟨h₂,h₃,h₄⟩ := hj _ hx _ hJ
    have hj₁ : j 1 = 0 := hJ.2.1
    interval_cases n <;> norm_num [hj₁,hε] <;> assumption
  · interval_cases n <;> norm_num [Nat.factorial] <;> linarith

lemma jets (H : Chart R β U S₀ A₀ L)
    (he : ∀ K : ℝ, ∀ᶠ i in R.l, EnergyError v B.d U M β.field (R.h i) (e₀ i)
      (A₀ i).chart (R.h i ^ K))
    (hf : ∀ K : ℝ, ∀ᶠ i in R.l, Fits v M (R.h i) (e₀ i) d (R.h i ^ K)) :
    BallZero.Jets R (fun i => (A₀ i).chart.G 0) d := by
  intro K
  filter_upwards [H.jets.present,he (K+1),hf (K+1),R.pos,
    RankOne.shrink_bound R (lt_add_one K) 200000 zero_lt_one] with i hc he' hf' hp hb
  obtain ⟨Φ,D,hj⟩ := hf'
  rw [_root_.one_mul] at hb
  exact ⟨Φ,D,fun _ hn => (estimate hc he' D.toFourth (Real.rpow_nonneg hp.le _) hj hn).trans hb.le⟩

end Corner.StaticRoot
