module
public import Resonant.Verge.Paths

@[expose] public noncomputable section
namespace Corner.Verge
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
open Gauge Lens OuterPath Weave FirstTrace Plumb Physical
variable {q : ι → ℝ} {U : ι → X → ℝ} {B : ι → X → ℝ} {V : ι → Y → ℝ}
variable {N : ℕ} {M : Setup N} {b : ι → Probe M} {L A : ℝ}
    {p : Probe M} {u : Piece N} {v : Normal} {P : Product M v}
    {d : Data N} {y : E N} {s r t h : ℝ} {c : Sample.Path N} {R : Set (E N)}
variable {z n₀ : E N} {D₀ : Set (E N)}


lemma edge_total (P : Product M v) (hv : Calibrated v) (k : ℕ) :
    ∃ C > 0, ∀ p : Probe M, p.t = 0 → ∀ z ∈ frontier p.d.Ω, ∀ n,
      Outward p.d.Ω z n → ∀ s ∈ Set.Ico 0 M.r, p.x = z-s • n →
      Plumb.Simple (edgeLine P k p z n s) (C*p.h^3) := by
  obtain ⟨U,hU,he⟩ := (Modes.wave 1 le_rfl 0).log_evolves k
  obtain ⟨B,hB,hb⟩ := rate_bound M hU
  obtain ⟨C,hC,hc⟩ := rem_bound P hv k
  obtain ⟨A,hA,ha⟩ := edge_bound M
  refine ⟨C+B*A,by positivity,fun p ht z hz n hn s hs hx => ?_⟩
  have hd := p.spot.member
  have hf : OuterPath.Far M p.spot := by
    change p.x ∈ M.distant p.d
    rw [hx]
    exact edge_far M hd ((M.fits _ hd).ray_in (M.P.compact.1 _ hd) hz hn hs)
  refine (((hc p hf).add ((ha p hf).scalar _)).congr
    (edge_formula P k he p ht hz hn hs hx)).mono ?_
  have hr := hb _ hd _ hz _ hn _ hs _ p.pos
  rw [← hx] at hr
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hr hA.le)).trans_eq (by ring)

def outerLine (P : Product M v) (k : ℕ) (p : Probe M) : Line :=
  fun t =>
    let a := p.c.run (p.t+t)
    logD k (fun u => P.f a p.D u p.x - a.d.m p.x) p.h

lemma outer_total (P : Product M v) (hv : Calibrated v) (k : ℕ) :
    ∃ C > 0, ∀ p : Probe M, p.x ∈ p.d.closed \ p.d.strip →
      M.r ≤ Metric.infDist p.x (frontier p.d.Ω) →
      Plumb.Simple (outerLine P k p) (C*p.h^3) := by
  obtain ⟨C,hC,hc⟩ := rem_bound P hv k
  refine ⟨C,hC,fun p hx hs =>
    (hc p (distance_gap M p.spot.member hx)).congr (.of_forall fun t => ?_)⟩
  let a := p.c.run (p.t+t)
  have hcut : M.χb (depth a.d p.x) = 0 :=
    cut_off M.cut.wallCut ((show M.r ≤ bdryDist a.d p.x from hs).trans
      (foot_ray a.valid _).2.ge)
  change logD k (fun u => P.f a p.D u p.x - a.d.m p.x) p.h =
    logD k (fun u => P.f a p.D u p.x - (a.d.m p.x + firstWall M a p.D u p.x)) p.h
  simp only [firstWall,headTerm,edge,RefBuild.amplitude,hcut,neg_zero,zero_mul,mul_zero,add_zero]

lemma renorm (M : Setup N) (hC : 0 < C) :
    ∃ D > 0, ∀ p : Probe M, C*p.h^3 ≤ D*p.h^3/(p.h+|p.d.q p.x|) := by
  obtain ⟨G,hG,hg⟩ := gaps M.P.compact 0
  refine ⟨C*(1+G),by positivity,fun p => ?_⟩
  have hu := hg _ p.spot.member _ p.spot.closed
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hu
  have hp := p.pos
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (add_le_add p.small hu) (by positivity :
    0 ≤ C*p.h^3)).trans_eq (by ring)


end Corner.Verge
