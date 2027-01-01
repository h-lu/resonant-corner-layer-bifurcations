module
public import Resonant.Centers.Root
public import Resonant.Reference.LogOne

@[expose] public noncomputable section
namespace Corner.Centers
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f g : Line} {a b x y h c r s u t C A B ε δ ρ η : ℝ} {n m j i : ℕ}


def energy (v : Normal) (M : Cylinder) (n m : ℕ) (h : ℝ) :=
  (h * normFreq M.ρ n m)^2 - v.a

lemma energy_eq (v : Normal) (M : Cylinder) (n m : ℕ) (h : ℝ) :
    energy v M n m h = (meridianK M h n)^2 + (h*m)^2 - v.a := by
  rw [energy,mul_pow,freq_sq,meridianK]
  ring

lemma comparison (v : Normal) (M : Cylinder) (n m : ℕ) (h : ℝ) :
    waveCompare v M h n m = energy v M n m h + h*avg (betaZero v M) := by
  rw [energy_eq,waveCompare]
  ring

def drift (v : Normal) (M : Cylinder) (C : ℝ) := C + |avg (betaZero v M)|

lemma drift_pos (v : Normal) (M : Cylinder) (hC : 0 < C) : 0 < drift v M C :=
  add_pos_of_pos_of_nonneg hC (abs_nonneg _)

lemma error (he : LevelLaw v M L c C h) (hC : 0 < C) (hh : h ∈ Ioc (0:ℝ) 1)
    (hn : NearEnergy v M L c h n m) (s : Bool) :
    |L h n m s - energy v M n m h| ≤ drift v M C * h := by
  have hu := he.2.2 n m hn s
  rw [comparison] at hu
  refine (abs_sub_le _ (energy v M n m h + h*avg (betaZero v M)) _).trans ?_
  rw [add_sub_cancel_left,abs_mul,abs_of_pos hh.1,drift,add_mul,mul_comm h |avg (betaZero v M)|]
  exact add_le_add (hu.trans (mul_le_mul_of_nonneg_left
    (by nlinarith [hh.1,hh.2] : h^2 ≤ h) hC.le)) le_rfl

def admissible (M : Cylinder) (m : ℕ) := M.toroidal = true ∨ m = 0

structure Control (v : Normal) (M : Cylinder) (L : Levels) (ε r B : ℝ) : Prop where
  interval : 0 < ε
  width : 0 < r
  cost : 0 < B
  close : ∀ n m, admissible M m → ∀ h ∈ Ioo 0 ε, |energy v M n m h| ≤ r/2 →
    ∀ s, |L h n m s - energy v M n m h| ≤ B*h
  rises : ∀ n m, admissible M m → ∀ s, Rising (fun h => L h n m s) r ε

lemma rises_at (hC : 0 < C) (hr : r ≤ c) (ha : r ≤ v.a/4)
    (hh : h ∈ Ioc (0:ℝ) 1) (hd : drift v M C * h ≤ r/2) (he : LevelLaw v M L c C h)
    (hm : admissible M m) {s : Bool} (hs : |L h n m s| ≤ r)
    (hw : NearEnergy v M L c h n m → WaveSpeed M L h C n m s) :
    r ≤ h * deriv (fun t => L t n m s) h := by
  have hn : NearEnergy v M L c h n m := ⟨hm,.inr ⟨s,hs.trans hr⟩⟩
  have hu := abs_le.mp ((error he hC hh hn s).trans hd)
  rw [energy_eq] at hu
  obtain ⟨hf,hv⟩ := hw hn
  rw [RefBuild.log_one hf] at hv
  have hc : C * (if M.toroidal then h^2 else h) ≤ r/2 := by
    refine le_trans (b := drift v M C * h) ?_ hd
    refine mul_le_mul (le_add_of_nonneg_right (abs_nonneg _)) ?_ ?_ (drift_pos v M hC).le
    · split <;> nlinarith [hh.1,hh.2]
    split <;> nlinarith [hh.1]
  linarith only [(abs_nonneg _).trans hs,ha,hu.2,(abs_le.mp hs).1,(abs_le.mp (hv.trans hc)).1]


end Corner.Centers
