module
public import Resonant.Bend.Identity

@[expose] public noncomputable section
namespace Corner.Bend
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
open Reading Reading.SectionPoint
open Reading.Survey
variable {σ : ℝ} {d : Data N} {c : Sample.Path N}


def chooseSide (r : ℝ) : ℝ := if r < 0 then -1 else 1
lemma is_side (r : ℝ) : Side (chooseSide r) := by unfold Side chooseSide; split <;> simp
lemma sign_ok (r : ℝ) : 0 ≤ chooseSide r * r := by
  unfold chooseSide
  split <;> simp <;> linarith

def adaptive (P : Product M v) : SymbolFamily M := fun p => first P (chooseSide p.r) p

lemma adaptive_bound (P : Product M v) (hv : Calibrated v) :
    Weighted (bracket 2 (-1)) SectionPoint.origin (readSymbol false (adaptive P) 2) := by
  refine sampled (V := adaptive P) ?_ (fun p => first_reg P hv (is_side _) p) false 2
  refine Gauge.either (first_growth P hv (σ := -1) (.inl rfl))
    (first_growth P hv (σ := 1) (.inr rfl)) fun p => ?_
  unfold adaptive chooseSide
  split
  · exact Or.inl .rfl
  exact Or.inr .rfl

def sizeAt (h s : ℝ) := h^2*br (-1) s + h^3
def envelope (p : SectionPoint M) := sizeAt p.h p.s

lemma envelope_pos (p : SectionPoint M) : 0 < envelope p :=
  add_pos (bracket_pos 2 (-1) p) (pow_pos p.pos _)

lemma high_bound (P : Product M v) (k : ℕ) :
    Weighted (envelope (M := M)) SectionPoint.origin (traceHigh P k) := by
  refine Weighted.sum (B := fun i => readSymbol false (layerSheet P i) (i+1))
    envelope_pos fun i hi => (layer_bound P false i (i+1)).mono fun p => ?_
  have hi' := (Finset.mem_Ico.mp hi).1
  have hm : idx i = 0 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi'
    rfl
  have hu := bracket_le (m := idx i) (m' := 0) (show 3 ≤ i+1 by omega) hm.le p
  have he : bracket 3 0 p = p.h^3 := by simp [bracket,br]
  rw [he] at hu
  exact hu.trans (le_add_of_nonneg_left (bracket_pos 2 (-1) p).le)

lemma adaptive_eq (P : Product M v) (p : SectionPoint M) :
    readSymbol false (adaptive P) 2 p =
      readSymbol false (first P (chooseSide p.q.r)) 2 p := by
  -- At p the symbol is evaluated only at p.q. Keep the family variable during reduction.
  have step (F : ℝ → SymbolFamily M) (A : SymbolFamily M)
      (hA : A = fun q => F (chooseSide q.r) q) :
      readSymbol false A 2 p = readSymbol false (F (chooseSide p.q.r)) 2 p := by
    subst A
    rfl
  exact step (first P) (adaptive P) rfl

lemma adaptive_decomp (P : Product M v) (hv : Calibrated v) (hk : 1 ≤ k) (p : SectionPoint M) :
    raw P p =ᶠ[𝓝 p.origin] p.readAt false (P.f - innerPart P.R k) +
      (readSymbol false (adaptive P) 2 + traceHigh P k) p := by
  rw [Pi.add_apply,adaptive_eq]
  exact trace_eq P hv hk p (is_side p.q.r) (sign_ok p.q.r)

lemma raw_bound (P : Product M v) (hv : Calibrated v) :
    Weighted envelope SectionPoint.origin (raw P) := by
  refine combine (fast := false) envelope_pos fun n => ?_
  let k := 1+2*n
  have hk : 1 ≤ k := by unfold k; omega
  have ha : Weighted envelope SectionPoint.origin (readSymbol false (adaptive P) 2) :=
    (adaptive_bound P hv).mono fun p => le_add_of_nonneg_right (pow_nonneg p.pos.le _)
  refine ⟨(k:ℝ)+2,P.f - innerPart P.R k,readSymbol false (adaptive P) 2 + traceHigh P k,
    P.inner (b := probe) hv (fun p => p.q.hit_mem) k,ha.plus (high_bound P k),fun p => ?_,
    adaptive_decomp P hv hk⟩
  have he : ((3:ℕ):ℝ) ≤ (k:ℝ)+2-expo*n := by
    unfold k expo
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu := Real.rpow_le_rpow_of_exponent_ge p.pos p.small he
  rw [Real.rpow_natCast] at hu
  exact hu.trans (le_add_of_nonneg_left (bracket_pos 2 (-1) p).le)


end Corner.Bend
