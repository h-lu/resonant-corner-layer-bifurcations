module
public import Resonant.Gauge.Variation

@[expose] public noncomputable section
namespace Corner.Gauge
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
variable {N : ℕ} {d : Data N} {x y : E N} {f₀ : ℝ → Field N}
  {P : Pool N} {v : Normal} {R : Whorl.Branches P v}
  {d₀ : ι → Data N} {u : ι → E N} {B : ι → Field N}
  {b : ι → Spot P} {c : Sample.Path N} {D : Set (E N)}


open FirstTrace

structure Trial (P : Pool N) (d₀ : ι → Data N) where
  index : ι
  g : Field N
  valid : g ∈ P.Y (d₀ index) ∨ g = 0

namespace Trial
variable (hP : ∀ i, d₀ i ∈ P.S) (p : Trial P d₀)

def path : Sample.Path N where
  base := ⟨d₀ p.index,P.compact.1 _ (hP p.index)⟩
  g := p.g
  smooth := by
    rcases p.valid with h|h
    · exact P.directions.1 _ (hP _) _ h
    rw [h]
    exact fun _ _ => contDiffAt_const

def spot (hu : ∀ i, u i ∈ (d₀ i).closed) : Spot P :=
  ⟨p.path hP,hP _,p.valid,0,by simp,u p.index,hu _⟩

def field (G : ι → Data N → Field N) (t : ℝ) := G p.index (vary (d₀ p.index) p.g t)

lemma base (G : ι → Data N → Field N) : p.field G 0 = G p.index (d₀ p.index) := by
  simp only [field,vary,zero_smul,add_zero]
  rfl

end Trial

variable {G : ι → Data N → Field N}

def TrialBound (P : Pool N) (d₀ : ι → Data N) (u : ι → E N) (w : ι → ℝ)
    (G : ι → Data N → Field N) :=
  Weighted (fun p : Trial P d₀ => w p.index) (fun p => ((0:ℝ),u p.index))
    (fun p => Function.uncurry (p.field G))

lemma assemble_field {K : ι → Set (E N)} {L : ι → Field N → ℝ}
    (hv : ∀ p : Trial P d₀, FieldVariation (d₀ p.index) (K p.index) (p.field G) (speed (p.field G)))
    (hb : ∀ p : Trial P d₀, L p.index (p.field G 0) ≤ w p.index ∧
      L p.index (speed (p.field G)) ≤ w p.index)
    (hs : ∀ p : Trial P d₀, Smooth (K p.index) (p.field G 0)) (i : ι) :
    AlongField (d₀ i) (P.Y (d₀ i)) (K i) (G i) (L i) (w i) := by
  let p : Trial P d₀ := ⟨i,0,Or.inr rfl⟩
  have hs' := hs p
  have hb' := (hb p).1
  rw [p.base] at hs' hb'
  refine ⟨hs',hb',fun g hg => ?_⟩
  let q : Trial P d₀ := ⟨i,g,Or.inl hg⟩
  exact ⟨_,hv q,(hb q).2⟩

lemma TrialBound.surface (h : TrialBound P d₀ u w G) (hP : ∀ i, d₀ i ∈ P.S)
    (hu : ∀ i, u i ∈ (d₀ i).surface)
    (hs : ∀ p : Trial P d₀, PulseTrace.Joint (d₀ p.index) (p.field G)) (j : ℕ) :
    ∃ C > 0, ∀ i, AlongField (d₀ i) (P.Y (d₀ i)) (d₀ i).surface (G i)
      (fun f => covNorm (d₀ i) f j (u i)) (C*w i) := by
  obtain ⟨C,hC,hc⟩ := pair_cov (P := P) (d₀ := fun p : Trial P d₀ => d₀ p.index)
    (A := fun p => p.field G) (u := fun p => u p.index)
    (fun _ => hP _) (fun _ => hu _) h j
  exact ⟨C,hC,assemble_field (K := fun i => (d₀ i).surface)
    (L := fun i f => covNorm (d₀ i) f j (u i))
    (fun p => (hs p).variation (P.compact.1 _ (hP _))) hc
    (fun p _ hy => section_smooth (hs p 0 _ hy))⟩

lemma TrialBound.closed (h : TrialBound P d₀ u w G) (hP : ∀ i, d₀ i ∈ P.S)
    (hs : ∀ p : Trial P d₀, ∀ t, ∀ x ∈ (d₀ p.index).closed,
      ContDiffAt ℝ ∞ (Function.uncurry (p.field G)) (t,x)) (j : ℕ) :
    ∃ C > 0, ∀ i, AlongField (d₀ i) (P.Y (d₀ i)) (d₀ i).closed (G i)
      (fun f => ‖iteratedFDeriv ℝ j f (u i)‖) (C*w i) := by
  obtain ⟨C,hC,hc⟩ := (restrict (A := fun p : Trial P d₀ => p.field G) h).bound j
  obtain ⟨D,hD,hd⟩ := (speed_bound (A := fun p : Trial P d₀ => p.field G) h).bound j
  refine ⟨max C D,by positivity,assemble_field (w := fun i => max C D * w i)
    (K := fun i => (d₀ i).closed) (L := fun i f => ‖iteratedFDeriv ℝ j f (u i)‖)
    (fun p => closed_variation (P.compact.1 _ (hP _)) (hs p)) ?_
    (fun p _ hx => section_smooth (hs p 0 _ hx))⟩
  intro p
  have hw : 0 < w p.index := Weighted.pos h p
  exact ⟨(hc p).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hw.le),
    (hd p).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hw.le)⟩


end Corner.Gauge
