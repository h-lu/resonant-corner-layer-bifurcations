module
public import Resonant.BlockDegree.Single

@[expose] public noncomputable section
namespace Corner.BlockDegree
open Set Filter Topology Metric 
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open BallZero PacketParts
open CenterRank (single)
variable {k n m j r : ℕ} {x y : E k} {a b c h t ε K J T S : ℝ}
  {q : Fin r → ℕ} {D : ∀ l, E k →L[ℝ] E (q l)}
  {v : Normal} {M : Fin r → Cylinder} {A : Set ℝ}
  {e : Fin k → Packet r} {e₀ : ∀ l, Fin (q l) → Packet 1}
  {Φ : E k → ℝ} {F : ∀ l, E (q l) → ℝ} {l : Fin r}
open BandRank (box Models Minimum)
open Away (Regime)
variable {ι : Type} {R : Regime ι} {Y : Cylinder} {L₀ : Fin r → Levels} {ψ₀ : Fin r → Traveling}

structure Narrow (R : Regime ι) (v : Normal) (Y : Cylinder) (T : ℝ) : Prop where
  large : 10 ≤ T
  flat : ∀ K : ℝ, ∀ᶠ i in R.l, ∀ a u, MMode v (single Y) (R.h i) a u →
    |a| ≤ R.h i ^ T → |a| ≤ R.h i ^ K

def Enough (v : Normal) (Y : Cylinder) :=
  ∀ R : Regime ℝ, R.l.NeBot → SlowScale.Decides R → ∀ T, Narrow R v Y T →
    ∀ K : ℝ, ∀ᶠ i in R.l, Ready v Y (R.h i) (box (R.h i) T) (R.h i ^ K)

lemma narrow (H : Models v M L₀ ψ₀) (hm : BandRank.Minimum R v M T k) (l : Fin r) :
    Narrow R v (M l) T := by
  refine ⟨hm.large, fun K => ?_⟩
  filter_upwards [H.all R,hm.flat K] with i hi ht a u hu hU
  exact ht _ _ (put_mode hi.1.some hu) hU

theorem sufficient (H : Models v M L₀ ψ₀) (he : ∀ l, Enough v (M l)) :
    BandRank.Sufficient v M := by
  intro R hn hd T k hm
  refine ⟨10,fun K => ?_⟩
  have hs : ∀ᶠ i in R.l, ∀ l, Ready v (M l) (R.h i) (box (R.h i) T) (R.h i ^ (K+1)) :=
    eventually_all.mpr fun l => he l R hn hd T (narrow H hm l) (K+1)
  filter_upwards [R.pos,H.all R,hm.flat K,hs,
    RankOne.shrink_bound R (lt_add_one K) (r:ℝ) zero_lt_one,
    RankOne.shrink_bound R (show (9:ℝ)<10 by norm_num) 1
      (show (0:ℝ) < (1/(r+1:ℝ))^3 by positivity)] with i hp hi ht hh hb ha e hf
  rw [one_mul,mul_comm] at ha
  rw [one_mul] at hb
  exact fit hi.1.some hf hp (fun a hx u hu => ht a u hu (abs_le.mpr hx))
    (Real.rpow_nonneg hp.le _) hh ha.le hb.le

theorem solutions {N : ℕ} {d : Data N} {U : Family N} {D : Set (E N)}
    {P : Feet N r} {b : Field N} (H : Models v M L₀ ψ₀) (he : ∀ l, Enough v (M l))
    (ha : TubeChart.Assembly v d D U P M b) :
    BandRank.Approx d U := BandRank.solutions H ha (sufficient H he)

end Corner.BlockDegree
