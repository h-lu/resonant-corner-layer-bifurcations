module
public import Resonant.Verge.Formula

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


def wallRem (P : Product M v) : Piece N := P.f - (fixedField base + firstWall M)

def edgeLine (P : Product M v) (k : ℕ) (p : Probe M) (z n : E N) (s : ℝ) : Line :=
  fun t =>
    let a := p.c.run (p.t+t)
    logD k (fun u => P.f a p.D u p.x - a.d.m p.x - boundaryTerm a.d M.χb u z n s) p.h

lemma edge_bound (M : Setup N) : ∃ C > 0, ∀ p : Probe M,
    OuterPath.Far M p.spot → Plumb.Simple (lineAt p (fixedField (edge M))) C := by
  have ht := Cost.slow (L := expo) (b := fun i : Distant M => i.val)
    ((edge_stable M).bound fun i => i.property) expo_pos.le
  obtain ⟨C,hC,hb⟩ := simple_bound ht
  exact ⟨C,hC,fun p hp => (hb ⟨p,hp⟩).mono (by simp)⟩

lemma rem_bound (P : Product M v) (hv : Calibrated v) (k : ℕ) :
    ∃ C > 0, ∀ p : Probe M, OuterPath.Far M p.spot →
    Plumb.Simple (lineAt p (logPiece k (wallRem P))) (C*p.h^3) := by
  have ht := P.boundary (b := fun i : Distant M => i.val) hv fun i => i.property
  obtain ⟨C,hC,hb⟩ := simple_bound (ht.logarithm k)
  exact ⟨C,hC,fun p hp => (hb ⟨p,hp⟩).mono (by simp)⟩

lemma edge_formula (P : Product M v) (k : ℕ) {W : Line}
    (he : ∀ a c h : ℝ, 0 < h → logD k (eMode a c (pulse 1 0)) h = eMode a c W h)
    (p : Probe M) (ht : p.t = 0) (hz : z ∈ frontier p.d.Ω) (hn : Outward p.d.Ω z n₀)
    (hs : s ∈ Set.Ico 0 M.r) (hx : p.x = z-s • n₀) :
    edgeLine P k p z n₀ s =ᶠ[𝓝 0] lineAt p (logPiece k (wallRem P)) +
      (fun t => rateDifference W (rate p.d p.x) (rate p.d z) s p.h *
        lineAt p (fixedField (edge M)) t) := by
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one] with t hu
  let a := p.c.run (p.t+t)
  have ha : Fits M.cut a.d := (M.fits _ p.spot.member).mean a.d.p
  have hh : |p.t+t| ≤ 1 := by rw [ht,zero_add]; exact (abs_lt.mpr hu).le
  let q : Track M := ⟨p.c,p.spot.member,p.spot.dir,p.D,p.label,p.t+t,hh,p.h,p.pos,p.small⟩
  let G := fun h => P.f a p.D h p.x - a.d.m p.x
  let E₁ := fun h => firstWall M a p.D h p.x
  let E₂ := fun h => boundaryTerm a.d M.χb h z n₀ s
  have hG : ContDiffAt ℝ ∞ G p.h :=
    (at_h (q.regular P.bound p.x p.spot.closed)).sub contDiffAt_const
  have h₁ : E₁ = eMode (rate p.d p.x*s) (edge M a p.x) (pulse 1 0) := by
    unfold E₁
    rw [hx]
    exact leading_eq ha hz hn hs _
  have h₂ : E₂ = eMode (rate p.d z*s) (edge M a p.x) (pulse 1 0) := by
    rw [hx]
    exact boundary_eq ha hz hn hs
  have hu₁ : ContDiffAt ℝ ∞ E₁ p.h := h₁.symm ▸ (Modes.wave _ le_rfl 0).eMode_diff p.pos _ _
  have hu₂ : ContDiffAt ℝ ∞ E₂ p.h := h₂.symm ▸ (Modes.wave _ le_rfl 0).eMode_diff p.pos _ _
  have hR : (fun h => wallRem P a p.D h p.x) = fun h => G h - E₁ h :=
    funext fun h => (sub_add_eq_sub_sub _ _ _)
  change logD k (fun h => G h - E₂ h) p.h =
    logD k (fun h => wallRem P a p.D h p.x) p.h +
      rateDifference W (rate p.d p.x) (rate p.d z) s p.h * edge M a p.x
  rw [hR,log_sub hG hu₂,log_sub hG hu₁,h₁,h₂,he _ _ _ p.pos,he _ _ _ p.pos]
  unfold eMode rateDifference
  ring

end Corner.Verge
