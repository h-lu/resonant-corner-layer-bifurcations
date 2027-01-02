module
public import Resonant.Reading.Pull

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


abbrev Sheet (M : Setup N) := SectionPoint M → Input N → ℝ
abbrev SymbolFamily (M : Setup N) := Marked M.P → Ray N → Line

def readSymbol (fast : Bool) (V : SymbolFamily M) (j : ℕ) : Sheet M :=
  fun p z => p.step z ^ j * V p.q (p.rayAt fast z) (p.param fast z)

def bracket (k : ℕ) (m : ℤ) (p : SectionPoint M) := p.h^k * br m p.s

lemma bracket_pos (k : ℕ) (m : ℤ) (p : SectionPoint M) : 0 < bracket k m p :=
  mul_pos (pow_pos p.pos _) (br_pos ..)

lemma bracket_le {m' : ℤ} (hk : k ≤ j) (hm : m ≤ m') (p : SectionPoint M) :
    bracket j m p ≤ bracket k m' p :=
  mul_le_mul (pow_le_pow_of_le_one p.pos.le p.small hk) (br_mono hm _) (br_pos ..).le
    (pow_nonneg p.pos.le _)

lemma sampled {V : SymbolFamily M} (hg : Growth Marked.start m V)
    (hr : ∀ p, Reg (zone p.mark.c) (V p)) (fast : Bool) (j : ℕ) :
    Weighted (bracket j m) SectionPoint.origin (readSymbol fast V j) := by
  have ha := ray_tame M fast
  have hs := param_tame M fast
  have h : Weighted (fun p : SectionPoint M => br m (p.param fast p.origin))
      SectionPoint.origin (fun p z => V p.q (p.rayAt fast z) (p.param fast z)) := by
    refine Growth.sample (W := fun p : SectionPoint M => V p.q) ?_ ?_ ha ?_
    · simp_rw [ray_origin]; exact hg.reindex SectionPoint.q
    · simp_rw [ray_origin]
      exact fun p => ⟨zone p.c,zone_open p.c,p.q.mem,hr p.q⟩
    · simp_rw [param_origin]; exact hs
  simp_rw [param_origin] at h
  exact (step_pow M j).mul h

def layerSheet (P : Product M v) (i : ℕ) : SymbolFamily M :=
  fun p => chartLayer P.R p.mark.c p.D i

lemma layer_bound (P : Product M v) (fast : Bool) (i j : ℕ) :
    Weighted (bracket j (idx i)) SectionPoint.origin (readSymbol fast (layerSheet P i) j) :=
  sampled (chartLayer_growth P.R i)
    (fun p => chartLayer_reg (c := p.mark.c) P.R p.label i) fast j

lemma rest_bound (P : Product M v) (l : ℕ) :
    Weighted (bracket (l+1) (l+2)) SectionPoint.origin
      (readSymbol (M := M) true (Gauge.tail P.R l) (l+1)) :=
  sampled (rest_growth P.R l) (fun p => rest_reg (c := p.mark.c) P.R p.label l) true _


end Corner.Reading
