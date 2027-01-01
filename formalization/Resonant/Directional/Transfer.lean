module
public import Resonant.Directional.Slice

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {N : ℕ} {B : Base N} {d : Data N} {U F : Family N} {χ : RealChart N}
  {φ ψ g : Field N} {u v w : X B} {i : ℕ} {h H a b δ r t x y μ L A₀ T p K β : ℝ}


structure Common (d d' : Data N) : Prop where
  domain : d.Ω = d'.Ω
  mean : d.p = d'.p

namespace Common
variable {d' : Data N} (m : Common d d')
include m

lemma closed : d.closed = d'.closed := congrArg closure m.domain

lemma classical : ClassicalField d φ ↔ ClassicalField d' φ := by
  simp only [ClassicalField,Neumann,m.domain,m.closed]

lemma pairing : Pairing d φ ψ = Pairing d' φ ψ := by rw [Pairing,Pairing,m.domain]

lemma apply : P d h φ ψ = P d' h φ ψ := by
  funext z
  rw [P,Lin,m.mean]
  rfl

lemma mode : Mode d h φ b ψ ↔ Mode d' h φ b ψ := by
  simp only [Mode,m.classical,m.pairing,m.apply,m.domain]

lemma level : Level d h φ b ↔ Level d' h φ b := by simp only [Level,m.mode]
lemma count {S : Set ℝ} : Count d h φ S i ↔ Count d' h φ S i := by
  simp only [Count,m.mode,m.pairing]

lemma only : OnlyLevel d h φ r μ ↔ OnlyLevel d' h φ r μ := by
  simp only [OnlyLevel,Nearest,m.level,m.count]
end Common

namespace Slice
variable (s : Slice B d U χ H L T t)
include s

lemma mean : Smooth B.d.closed d.p := s.closed ▸ s.hp
abbrev physical (s : Slice B d U χ H L T t) := alter B s.mean

lemma common : Common d s.physical.d := ⟨s.domain,rfl⟩

lemma regular : At s.physical U (timeH H t) := by
  refine ⟨s.time,s.common.classical.mp ⟨?_,s.neu⟩,fun _ hx => s.reg _ (s.common.closed.symm ▸ hx)⟩
  exact fun _ hx => (joint_slice (s.reg _ hx)).of_le (by simp)

lemma margin :
    ∃ i, Margin s.physical U (timeH H t) i (H^L) ∧
      Crossing.level s.physical U i (timeH H t) = χ.b t := by
  have hr := s.regular
  obtain ⟨i,hi⟩ := one_index hr.spectrum (s.common.count.mp s.frame.2.2.2.1)
  have he : Crossing.level s.physical U i (timeH H t) = χ.b t :=
    (hr.level i).trans ((hi i).mpr rfl)
  refine ⟨i,⟨hr,Real.rpow_pos_of_pos s.pos _,he.symm ▸ s.center,fun j hj => ?_⟩,he⟩
  apply s.gap _ (s.common.level.mpr (hr.ordered j).1)
  rw [hr.level]
  exact mt (hi j).mp hj

lemma isolation (hv : Realizes s.physical (χ.ψ t) v) :
    LineAt (B := s.physical) (timeH H t) (Crossing.potential s.physical U (timeH H t))
      (χ.b t) v (3*H^L/4) := by
  obtain ⟨i,hi,he⟩ := s.margin
  have hm := simple_of_mode s.regular (s.common.count.mp s.frame.2.2.2.1)
    (s.common.mode.mp s.frame.2.2.1) hv
  rw [← he] at hm ⊢
  exact ⟨s.time,by have := hi.pos; positivity,at_margin hi hm.fixed hm.unit⟩

end Slice
end Corner.Directional
