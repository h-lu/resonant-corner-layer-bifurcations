module
public import Resonant.Passage.Gap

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


def levels (F : Arc S M h δ) (t : Param) := (F.resolution t.2).val

def Hits (v : Normal) (F : Arc S M h δ) (r : ℝ) :=
  ∀ (t : Param) (n : ℕ), meridianK M h n ∈ Icc (low v) (high v) →
    Two (levels F t) (aim (bulk v M h) (h * avg (betaZero v M)) t n) r

lemma segment (ha : 0 < v.a) (G : Ground v S γ) (F : Arc S M h δ)
    (hb : b ≤ v.a/2) (hg : b ≤ γ) (he : h*M.ρ ≤ 1) (hr : 0 ≤ r)
    (ht : Hits v F r) :
    Track (levels F) (bulk v M h) (h * avg (betaZero v M)) b (h * gap v M)
      (h * span v M) (4 * δ * radius S γ) r := by
  have hh := F.valid.hp
  have hρ := F.valid.rho
  refine ⟨around ha hρ hh he hb,mul_pos hh (pos_span v hρ),hr,
    fun t => (F.resolution t.2).mono,?_,?_,?_⟩
  · intro n hn σ
    have ho := F.order (show (0:ℝ) ∈ Icc (0:ℝ) 1 from (0:Param).2) (ix n σ)
    rw [Rungs.zero] at ho
    exact exact_value (σ := σ) G ho (Or.inr ((le_abs_self _).trans (hn.trans hg)))
  · exact fun t n hn => ht t n (interval hρ hh (hn.trans hb))
  intro s t n hn σ
  exact travel (σ := σ) G F s.2 t.2 ((le_abs_self _).trans (hn.trans hg))
    (F.order s.2 _) (F.order t.2 _)

def drift (v : Normal) (M : Cylinder) (S : Scale) (γ h δ : ℝ) :=
  (4 * span v M / gap v M) * (4 * δ * radius S γ + |h * avg (betaZero v M)| + h)

lemma drift_pos (ha : 0 < v.a) (G : Ground v S γ) (F : Arc S M h δ) :
    0 < drift v M S γ h δ := by
  have hh := F.valid.hp
  have hk := F.rel.1
  have hp := pos_span v F.valid.rho
  have hg := pos_gap ha F.valid.rho
  have hr := radius_pos G
  unfold drift
  positivity

lemma drift_bound (ha : 0 < v.a) (G : Ground v S γ) (F : Arc S M h δ)
    (hr : 2*r ≤ h * gap v M / 2) :
    (h * span v M) / drift v M S γ h δ * (4 * δ * radius S γ + |h * avg (betaZero v M)|)
      + 2*r < h * gap v M := by
  have hh := F.valid.hp
  have hp := pos_span v F.valid.rho
  have hg := pos_gap ha F.valid.rho
  have hd := drift_pos ha G F
  set A := 4 * δ * radius S γ + |h * avg (betaZero v M)|
  have he : (h * span v M) / drift v M S γ h δ * A < h * gap v M / 4 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hd,drift]
    change h * span v M * A < h * gap v M / 4 * (4 * span v M / gap v M * (A + h))
    field_simp
    linarith only [hh]
  linarith only [he,hr,mul_pos hh hg]


end Corner.Passage
