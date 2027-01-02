module
public import Resonant.Passage.Segment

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


lemma shrink (ha : 0 < v.a) (G : Ground v S γ) :
    Ground v S (min γ (v.a/2)) :=
  ⟨G.potential,G.bottom,G.first,lt_min G.pos (half_pos ha),
    fun _ hj => (min_le_left ..).trans (G.gap _ hj)⟩

lemma endpoint_eq (D : Window v S M L γ h δ) (F : Arc S M h δ) (n : ℕ) (σ : Bool) :
    L h n 0 σ = levels F 1 (ix n σ) :=
  (D.read n 0 σ).unique (F.order (1:Param).2 _)

structure Setup (v : Normal) (M : Cylinder) (S : Scale) (L : Levels) (γ h δ : ℝ) : Prop where
  win : Window v S M L γ h δ
  tiny : δ ≤ 1/2
  axis : 0 < v.a
  cap : γ ≤ v.a/2
  length : h*M.ρ ≤ 1
  reserve : drift v M S γ h δ + h * span v M ≤ γ/2

lemma Setup.arc (H : Setup v M S L γ h δ) : Arc S M h δ :=
  ⟨H.win.valid,H.win.rel,H.tiny⟩

lemma compare_zero (v : Normal) (M : Cylinder) (h : ℝ) (n : ℕ) :
    waveCompare v M h n 0 = bulk v M h n + h * avg (betaZero v M) := by
  simp [waveCompare,bulk]

lemma near_zero (D : Window v S M L γ h δ) (hc : c ≤ γ/8)
    (hn : NearEnergy v M L c h n 0) : |bulk v M h n| ≤ γ/4 := by
  simpa [cell] using D.near hc hn

lemma Setup.finish (H : Setup v M S L γ h δ)
    (hr : 0 ≤ r) (hb : 2*r ≤ h * gap v M / 2)
    (ht : Hits v H.arc r) (hn : |bulk v M h n| ≤ γ/2) (σ : Bool) :
    |L h n 0 σ - waveCompare v M h n 0| ≤ r := by
  have G := H.win.ground
  have H₀ := segment H.axis G H.arc H.cap le_rfl H.length hr ht
  have he := drift_pos H.axis G H.arc
  have hk : 0 ≤ 4 * δ * radius S γ :=
    mul_nonneg (mul_nonneg (by norm_num) H.win.rel.1) (radius_pos G).le
  rw [endpoint_eq H.win H.arc,compare_zero]
  exact H₀.finish he hk (drift_bound H.axis G H.arc hb)
    (by linarith only [H.reserve,hn]) σ

lemma Setup.near (H : Setup v M S L γ h δ) (hf : M.toroidal = false)
    (hr : 0 ≤ r) (hb : 2*r ≤ h * gap v M / 2)
    (ht : Hits v H.arc r) (hc : c ≤ γ/8) (hn : NearEnergy v M L c h n m) (σ : Bool) :
    |L h n m σ - waveCompare v M h n m| ≤ r := by
  have he := hn.1.resolve_left (by simp [hf])
  subst m
  exact H.finish hr hb ht ((near_zero H.win hc hn).trans (by linarith only [H.win.ground.pos])) σ


end Corner.Passage
