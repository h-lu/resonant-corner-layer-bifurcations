module
public import Resonant.Passage.Uniform
public import Resonant.Azimuth.Spectrum

@[expose] public noncomputable section
namespace Corner.Passage
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}


structure Fine (v : Normal) (M : Cylinder) (L : Levels) (c C h : ℝ) : Prop where
  valid : Strip.Valid M h
  axis : 0 < v.a
  plane : M.toroidal = false
  labels : ∀ n m s, COrdered v M h m (modeIndex n s) (L h n m s)
  sharp : Sharp v M L (4*c) C h
  narrow : c ≤ v.a/8
  length : h*M.ρ ≤ 1
  mean : |h * avg (betaZero v M)| ≤ v.a/8
  short : h * gap v M ≤ c
  error : 8 * (C*h^2) ≤ h * gap v M
  cube : 8 * h^3 < h * gap v M

namespace Fine
variable (H : Fine v M L c C h)
include H

lemma positive : 0 < h * gap v M := mul_pos H.valid.hp (pos_gap H.axis H.valid.rho)
lemma pos : 0 < c := H.positive.trans_le H.short

lemma lift (hn : NearEnergy v M L c h n m) : NearEnergy v M L (4*c) h n m := by
  have hc : c ≤ 4*c := by linarith only [H.pos]
  refine ⟨hn.1,hn.2.imp (fun hx => hx.trans hc) ?_⟩
  rintro ⟨s,hs⟩
  exact ⟨s,hs.trans hc⟩

lemma band (hn : NearEnergy v M L c h n m) : |waveCompare v M h n m| ≤ 2*c := by
  have he := H.lift hn
  rcases hn.2 with hb|⟨s,hs⟩
  · linarith only [H.pos,hb]
  have hh := H.sharp n m he s
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hs,abs_le.mp hh,H.error,H.short,H.pos]

lemma inner (hn : NearEnergy v M L c h n 0) : |bulk v M h n| ≤ v.a/2 := by
  have he := H.band hn
  rw [compare_zero] at he
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp H.mean,H.narrow,H.axis]

lemma momentum (hn : NearEnergy v M L c h n 0) :
    meridianK M h n ∈ Icc (low v) (high v) :=
  interval H.valid.rho H.valid.hp (H.inner hn)

lemma adjacent (hn : NearEnergy v M L c h n 0) :
    n ≠ 0 ∧ h * gap v M ≤ bulk v M h n - bulk v M h (n-1) ∧
    h * gap v M ≤ bulk v M h (n+1) - bulk v M h n := by
  obtain ⟨hz,h₁,h₂,_⟩ := around H.axis H.valid.rho H.valid.hp H.length le_rfl n (H.inner hn)
  exact ⟨hz,h₁,h₂⟩

lemma distinct (hn : NearEnergy v M L c h n 0) (hj : j ≠ n) :
    h * gap v M ≤ |waveCompare v M h j 0 - waveCompare v M h n 0| := by
  rw [compare_zero,compare_zero,add_sub_add_right_eq_sub]
  obtain ⟨_,hl,hu⟩ := H.adjacent hn
  rcases lt_or_gt_of_ne hj with hj|hj
  · exact (hl.trans (sub_le_sub_left (bulk_mono _ _ _ (show j ≤ n-1 by omega)) _)).trans
      (by rw [abs_sub_comm]; exact le_abs_self _)
  exact (hu.trans (sub_le_sub (bulk_mono _ _ _ (show n+1 ≤ j from hj)) le_rfl)).trans (le_abs_self _)

end Fine


end Corner.Passage
