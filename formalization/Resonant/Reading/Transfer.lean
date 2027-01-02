module
public import Resonant.Reading.Survey

@[expose] public noncomputable section
namespace Corner.Reading
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C : ℝ}
open Gauge Lens OuterPath Weave FirstTrace Plumb Physical
variable {q : ι → ℝ} {U : ι → X → ℝ} {B : ι → X → ℝ} {V : ι → Y → ℝ}
variable {N : ℕ} {M : Setup N} {b : ι → Probe M} {L A : ℝ}
    {p : Probe M} {u : Piece N} {v : Normal} {P : Product M v}
    {y : E N} {s r t h : ℝ} {R : Set (E N)}
variable {z n₀ : E N} {D₀ : Set (E N)}
variable {m : ℤ} {l : ℕ} {fast : Bool}
open SectionPoint
open Survey


lemma on_surface_bound {W : Survey M → ℝ} {G : Survey M → Data N → Field N}
    (h : Weighted (fun p : LineTest M => W p.index) (fun p => ((0:ℝ),p.index.y))
      (fun p => Function.uncurry (pulled p G)))
    (hs : ∀ p : LineTest M, PathSmooth p.index.data.surface (p.field G)) (j : ℕ) :
    ∃ C > 0, ∀ i, AlongField i.data (M.P.Y i.data) i.data.surface (G i)
      (fun f => covNorm i.data f j i.y) (C*W i) := by
  obtain ⟨C,hC,hc⟩ := pair_cov (P := M.P) (d₀ := fun p : LineTest M => p.index.data)
    (A := fun p => pulled p G) (u := fun p => p.index.y)
    (fun p => p.index.member) (fun p => p.index.surface) h j
  refine ⟨C,hC,assemble_field (K := fun i : Survey M => i.data.surface)
    (L := fun i f => covNorm i.data f j i.y)
    (fun p => (hs p).surface (M.P.compact.1 _ p.index.member)) ?_
    (fun p _ hy => section_smooth (hs p 0 (by simp) _ hy))⟩
  intro p
  have hd := M.P.compact.1 _ p.index.member
  have hq := pull_reg p (hs p)
  have h₁ : Smooth p.index.data.surface (p.field G 0) :=
    fun _ hy => section_smooth (hs p 0 (by simp) _ hy)
  have h₂ : Smooth p.index.data.surface (pulled p G 0) :=
    fun _ hy => section_smooth (hq 0 (by simp) _ hy)
  rw [surface_norm hd h₁ h₂ (pull_on p G 0) p.index.surface,
    surface_norm hd ((hs p).surface hd).1 (hq.surface hd).1 (pull_speed p G) p.index.surface]
  exact hc p

lemma via_sheet {W : Survey M → ℝ} {w' : SectionPoint M → ℝ} {f : Sheet M}
    {G : Survey M → Data N → Field N}
    (h : Weighted w' SectionPoint.origin f) (i k : ℕ)
    (hw : ∀ p : LineTest M, w' (select p) = W p.index)
    (he : ∀ p : LineTest M, Function.uncurry (pulled p G) = extract i k (f (select p)))
    (hs : ∀ p : LineTest M, PathSmooth p.index.data.surface (p.field G)) (j : ℕ) :
    ∃ C > 0, ∀ i, AlongField i.data (M.P.Y i.data) i.data.surface (G i)
      (fun f => covNorm i.data f j i.y) (C*W i) := by
  refine on_surface_bound ?_ hs j
  exact (((extracted h i k).reindex (select (M := M))).change hw).congr fun p =>
    (he p).eventuallyEq

lemma at_read (P : Product M v) (p : LineTest M) (ht : |t| ≤ 1)
    (hy : y ∈ p.index.data.surface) :
    ContDiffAt ℝ ∞ (fun z : Lens.Box N => P.U (vary p.index.data p.g z.2.1)
      p.index.labelSet z.1 z.2.2) (p.index.h,t,p.index.data.atR y p.index.r) := by
  have he : (fun z : Lens.Box N => P.U (vary p.index.data p.g z.2.1)
      p.index.labelSet z.1 z.2.2) = (posAt p t ht y hy).read P.f := by
    funext z
    exact congrFun (congrFun (family_run P.f (curve p) p.index.labelSet z.2.1) z.1) z.2.2
  rw [he]
  exact P.bound.smooth (posAt p t ht y hy)


end Corner.Reading
