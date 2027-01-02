module
public import Resonant.Plumb.Scalar

@[expose] public noncomputable section
namespace Corner.Plumb
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
open Gauge Lens OuterPath Weave FirstTrace
variable {q : ι → ℝ} {U : ι → X → ℝ} {B : ι → X → ℝ} {V : ι → Y → ℝ}
variable {N : ℕ} {M : Setup N} {b : ι → Probe M} {L A : ℝ}
    {p : Probe M} {u : Piece N} {v : Normal} {P : Product M v}
    {d : Data N} {y : E N} {s r t h : ℝ} {c : Sample.Path N} {R : Set (E N)}
variable {φ ψ : Line} {T : Refs N} {σ : ℝ}


def Mild (b : ι → Probe M) (A : ℝ) (u : Piece N) :=
  ∃ C > 0, ∀ i, Simple (lineAt (b i) u) (C*(b i).h^A)

lemma Mild.split {π ρ : ι → Prop} (ht : ∀ i, π i ∨ ρ i)
    (hπ : Mild (b ∘ (Subtype.val : Subtype π → ι)) A u)
    (hρ : Mild (b ∘ (Subtype.val : Subtype ρ → ι)) A u) : Mild b A u := by
  obtain ⟨C,hC,hc⟩ := hπ
  obtain ⟨D,hD,hd⟩ := hρ
  refine ⟨max C D,by positivity,fun i => ?_⟩
  rcases ht i with h|h
  · exact (hc ⟨i,h⟩).mono (mul_le_mul_of_nonneg_right (le_max_left ..) ((b i).pow _).le)
  exact (hd ⟨i,h⟩).mono (mul_le_mul_of_nonneg_right (le_max_right ..) ((b i).pow _).le)

variable (P : Product M v) (hv : Calibrated v)
include hv

lemma central_mean (hb : centralBand b) (hσ : Side σ)
    (hs : ∀ i, 0 ≤ σ*(b i).a.tube.ρ (b i).x) (k : ℕ) :
    Mild b 1 (logPiece k (P.f - fixedField base)) := by
  have h₁ := (P.inner hv hb 0).lower (B := 1) (by norm_num)
  have h₂ := ((Focus.direct hb).leading hv P.R hσ hs).loss (show 1 ≤ expo by norm_num [expo])
  have he := h₁.add h₂
  rw [sub_add_sub_cancel] at he
  obtain ⟨C,hC,hc⟩ := simple_bound (he.logarithm k)
  refine ⟨C,hC,fun i => (hc i).congr (.of_forall fun t => ?_)⟩
  let p := b i
  let a := p.c.run (p.t+t)
  have hu := side_mean_eq (T := a.tube) a.valid (x := p.x) ((Focus.direct hb).tube i) hσ (hs i)
  change logD k (fun r => P.f a p.D r p.x - a.d.m p.x) p.h =
    logD k (fun r => P.f a p.D r p.x - sideMean a.d a.tube σ p.x) p.h
  rw [hu]

lemma deviation (b : ι → Probe M) (k : ℕ) :
    Mild b 1 (logPiece k (P.f - fixedField base)) := by
  refine Mild.split (fun i => Lens.cover (b i)) ?_ ?_
  · let b' := b ∘ Subtype.val (p := fun i => (b i).x ∈ band (b i).d)
    have hh : centralBand b' := fun i => i.property
    refine Mild.split (fun i => le_total 0 ((b' i).a.tube.ρ (b' i).x)) ?_ ?_
    · exact central_mean P hv (fun _ => hh _) (.inr rfl) (fun i => by
        rw [one_mul]; exact i.property) k
    exact central_mean P hv (fun _ => hh _) (.inl rfl) (fun i => by
      rw [neg_one_mul]; exact neg_nonneg.mpr i.property) k
  let b' := b ∘ Subtype.val (p := fun i => OuterPath.Far M (b i).spot)
  have hh : exterior b' := fun i => i.property
  have h₁ := (P.outer hv hh 0).lower (B := 1) (by norm_num)
  have h₂ := (Range.direct hh).base_error P.built 0
  have he := h₁.add h₂
  rw [sub_add_sub_cancel] at he
  exact simple_bound (he.logarithm k)

end Corner.Plumb
