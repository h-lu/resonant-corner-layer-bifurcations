module
public import Resonant.Bend.First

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


lemma first_value (P : Product M v) (hv : Calibrated v) (p : Marked M.P)
    (hy : y ∈ p.mark.c.base.d.surface) (hr : |r| < p.mark.c.base.tube.R)
    (hσ : Side σ) (hs : 0 ≤ σ*r) (hh : 0 < h) (t : ℝ) :
    let a := p.mark.c.run t
    let W := P.R.layer a p.D
    let x := a.d.atR y r
    h^2 * first P σ p ((t,y),r) (r/h) =
      h * (W 0 x (r/h) + h * W 1 x (r/h)) -
        (if r = 0 then 0 else |a.d.q x|) - innerTerm v a.d p.D M.χ h y r := by
  let a := p.mark.c.run t
  have hw := P.R.tube hv a (D := p.D) p.label
  have ht := hw.gap_value a.valid p.label (y := y) hy hr hσ hs hh M.χ
  have hz : ((t,y),r) ∈ zone p.mark.c :=
    ⟨(p.mark.c.base.tube.near p.mark.c.base.valid hy).self_of_nhds,hr⟩
  have hs' : 0 ≤ σ*(r/h) := by rw [← mul_div_assoc]; exact div_nonneg hs hh.le
  have hp := peel_eq (diff_reg (M := M) hv hσ p) (zone_star _) hz (r/h)
  rw [difference_zero,zero_add] at hp
  have he := (difference_value P hv p hz hs').symm.trans hp
  change gapProfile a.tube (P.R.layer a p.D) M.χ σ (y,r) (r/h) = _ at he
  rw [he] at ht
  have ha : layerSheet P 1 p ((t,y),r) (r/h) = P.R.layer a p.D 1 (a.d.atR y r) (r/h) :=
    congrFun (via_value a.valid a.tube (y := y) hy (P.R.layer a p.D 1) r) _
  simp only [first,Pi.add_apply,Pi.mul_apply,time,ha]
  field_simp
  linear_combination ht

def traceHigh (P : Product M v) (k : ℕ) : Sheet M :=
  fun p z => ∑ i ∈ Finset.Ico 2 (k+1), readSymbol false (layerSheet P i) (i+1) p z

lemma high_eq (P : Product M v) (k : ℕ) (p : SectionPoint M) (z : Input N) :
    let a := p.c.run z.1.1.1
    traceHigh P k p z =
      (∑ i ∈ Finset.Ico 2 (k+1),
        powerT (i+1) * readP (.trace 1) (via a.tube (P.R.layer a p.D i)) : TraceFn N)
        (p.step z,p.footAt z,p.q.r) := by
  simp only [traceHigh,Finset.sum_apply]
  rfl

def raw (P : Product M v) : Sheet M := fun p z =>
  let a := p.c.run z.1.1.1
  traceError a.d (P.f a p.D (p.step z)) p.q.r (p.footAt z) -
    innerTerm v a.d p.D M.χ (p.step z) (p.footAt z) p.q.r

lemma trace_eq (P : Product M v) (hv : Calibrated v) (hk : 1 ≤ k) (p : SectionPoint M)
    (hσ : Side σ) (hs : 0 ≤ σ*p.q.r) :
    raw P p =ᶠ[𝓝 p.origin] p.readAt false (P.f - innerPart P.R k) +
      (readSymbol false (first P σ) 2 p + traceHigh P k p) := by
  filter_upwards [near_surface p false] with z hz
  let a := p.c.run z.1.1.1
  let x := a.d.atR (p.footAt z) p.q.r
  have hu : p.readAt false (P.f - innerPart P.R k) z =
      P.f a p.D (p.step z) x - inside a.d a.tube.ρ (P.R.layer a p.D) k (p.step z) x := by
    rw [readAt,Probe.read,at_target p z hz.1]
    rfl
  have ht := trace_series (T := a.tube) a.valid (P.R.layer a p.D) (y := p.footAt z) hz.1
    (r := p.q.r) hz.2 hk (p.step z) 1
  rw [← high_eq P k p z] at ht
  have he := first_value P hv p.q (r := p.q.r) (y := p.footAt z) hz.1 hz.2 hσ hs (p.positive z) z.1.1.1
  rw [Pi.add_apply,Pi.add_apply,hu]
  change P.f a p.D (p.step z) x - a.d.p x -
      (if p.q.r = 0 then 0 else |a.d.q x|) -
      innerTerm v a.d p.D M.χ (p.step z) (p.footAt z) p.q.r =
    _ + ((p.step z)^2 * first P σ p.q ((z.1.1.1,p.footAt z),p.q.r) (p.q.r / p.step z) + _)
  rw [inside,ht,he]
  ring


end Corner.Bend
