module
public import Resonant.ShapePulse.Weight
public import Resonant.Falloff.Inverse

@[expose] public noncomputable section
namespace Corner.ShapePulse
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open NormalODE ShapeODE
variable {v : Normal} {P : Revolution} {K I : Set ℝ}
  {a b h t x z r s c C ρ ε δ σ D : ℝ} {l k m n j i : ℕ} {p q : Plane}
  {F G U V : Profile} {f g : Line} {X Y : ℝ → Line} {m₀ m₁ : ℤ}

open Tangential.LineForm

def moments (F G : Profile) (ρ : ℝ) := Envelope.moment (fiber F ρ) (fiber G ρ)

lemma Pulse.moments (hf : Pulse I F) (hg : Pulse I G) (ho : IsOpen I) :
    SmoothPeriodic I (ShapePulse.moments F G) := by
  intro ρ hr
  refine ⟨((hf.slice hr).moment (hg.slice hr)).2,fun x => ?_⟩
  have h₁ := (hf.schwartz (-1)).bound
  have h₂ := (hg.schwartz (-1)).bound
  have hx := (opened ho).mem_nhds (show (ρ,x) ∈ Sector I from ⟨hr,trivial⟩)
  have ht := ((h₁.load_smooth (opened ho)).contDiffAt hx).inner ℝ
    ((h₂.load_smooth (opened ho)).contDiffAt hx)
  apply ht.congr_of_eventuallyEq
  filter_upwards [hx] with p hp
  exact (inner_ae (h₁.ae hp) (h₂.ae hp)).symm

def remainder (v : Normal) (F : Profile) : Profile :=
  fun p z => F p z - moments F (ground v) p.1 p.2 * v.φ z

lemma Light.remainder (hf : Light I F) (hv : Calibrated v) (ho : IsOpen I) :
    Light I (ShapePulse.remainder v F) :=
  hf.sub ((base hv I).scale (hf.toPulse.moments (base hv I).toPulse ho) ho) ho

def Response (v : Normal) (I : Set ℝ) (F U : Profile) :=
  Pulse I U ∧ ∀ p ∈ Sector I, ShiftedSolve v.lower (F p) (U p) v.a ∧ OrthogonalLine v.φ (U p)

lemma Response.slice (hu : Response v I F U) (hr : ρ ∈ I) :
    Envelope.Response v (fiber F ρ) (fiber U ρ) :=
  ⟨hu.1.slice hr, fun x => hu.2 (ρ,x) ⟨hr,trivial⟩⟩

lemma solve (hv : Calibrated v) (ho : IsOpen I) (hf : Pulse I F)
    (hp : ∀ p ∈ Sector I, OrthogonalLine v.φ (F p)) :
    ∃ U, Response v I F U := by
  obtain ⟨U,hU,he⟩ := NormalODE.ground hv (opened ho) hf.schwartz hp
  refine ⟨U,⟨fun m => ⟨hU m,fun ρ hr x => ?_⟩⟩,fun p hp => (he p hp).1⟩
  apply (he (ρ,x) ⟨hr,trivial⟩).2
  have hh := (he (ρ,x+period) ⟨hr,trivial⟩).1
  rw [(hf.sym 0).periodic ρ hr x] at hh
  exact hh

lemma Response.decay (hu : Response v I F U) (hv : Calibrated v) (hf : Fast I F) :
    Light I U := by
  refine ⟨hu.1,fun K hk hc b hb => ?_⟩
  obtain ⟨R,hR,hr⟩ := Falloff.growth hv b
  obtain ⟨A,hA,h₁⟩ := hf K hk hc b hb
  obtain ⟨B,hB,h₂⟩ := hu.1.value hk hc 0
  refine ⟨(A+B)*Real.exp (b*R),by positivity,fun ρ hρ x z => ?_⟩
  have hh (t) : |U (ρ,x) t| ≤ A+B := (show |U (ρ,x) t| ≤ B by simpa using h₂ ρ hρ t x).trans
    (le_add_of_nonneg_left hA.le)
  have hg (t) : |F (ρ,x) t| ≤ (A+B)*Real.exp (-(b*|t|)) :=
    (h₁ ρ hρ x t).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (Real.exp_pos _).le)
  rcases le_total |z| R with h|h
  · rw [mul_assoc,← Real.exp_add]
    exact (hh z).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (by linarith [mul_le_mul_of_nonneg_left h hb.le])))
  obtain ⟨σ,hσ,hz⟩ : ∃ σ, Side σ ∧ σ * |z| = z := by
    rcases le_total 0 z with h|h
    · exact ⟨1,Or.inr rfl,by rw [one_mul,abs_of_nonneg h]⟩
    exact ⟨-1,Or.inl rfl,by rw [neg_one_mul,abs_of_nonpos h,neg_neg]⟩
  have he (τ : ℝ) (ht : Side τ) :=
    Falloff.side hσ ht (hu.2 (ρ,x) ⟨hk hρ,trivial⟩).1 (by positivity) hb hR hr hh hg |z| h
  apply abs_le'.mpr
  exact ⟨by simpa [hz] using he 1 (Or.inr rfl),by simpa [hz] using he (-1) (Or.inl rfl)⟩

theorem projected (hv : Calibrated v) (ho : IsOpen I) (hf : Light I F) :
    ∃ U, Light I U ∧ Response v I (remainder v F) U := by
  have hh := hf.remainder hv ho
  obtain ⟨U,hu⟩ := solve hv ho hh.toPulse
    (fun p hp => Envelope.perp hv (hf.toPulse.slice hp.1) p.2)
  exact ⟨U,hu.decay hv hh.fast,hu⟩

end Corner.ShapePulse
