module
public import Resonant.Reading.Sample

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


/-- Choose a fresh truncation for each requested derivative order. -/
lemma combine {W : SectionPoint M → ℝ} {f : Sheet M} (hw : ∀ p, 0 < W p)
    (approx : ∀ n : ℕ, ∃ (A : ℝ) (u : Piece N) (B : Sheet M),
      Cost (probe (M := M)) expo A u ∧ Weighted W SectionPoint.origin B ∧
      (∀ p : SectionPoint M, p.h^(A-expo*n) ≤ W p) ∧
      (∀ p, f p =ᶠ[𝓝 p.origin] p.readAt fast u + B p)) :
    Weighted W SectionPoint.origin f := by
  refine ⟨hw,fun p => ?_,fun n => ?_⟩
  · obtain ⟨A,u,B,hu,hb,_,he⟩ := approx 0
    exact (((loss_at hu fast).smooth p).add (hb.smooth p)).congr_of_eventuallyEq (he p)
  obtain ⟨A,u,B,hu,hb,hw',he⟩ := approx n
  have ht := loss_at hu fast
  obtain ⟨C,hC,hc⟩ := ht.bound n
  obtain ⟨D,hD,hd⟩ := hb.bound n
  refine ⟨C+D,by positivity,fun p => ?_⟩
  rw [((he p).iteratedFDeriv ℝ n).eq_of_nhds,
    iteratedFDeriv_add_apply ((ht.smooth p).of_le (by simp)) ((hb.smooth p).of_le (by simp)),
    add_mul]
  refine (norm_add_le ..).trans (add_le_add ((hc p).trans ?_) (hd p))
  have hh := hw' p
  rw [Real.rpow_sub p.pos,Real.rpow_mul p.pos.le,Real.rpow_natCast,div_eq_mul_inv,
    ← inv_pow] at hh
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh hC.le

def remainder (P : Product M v) (k : ℕ) (A : ℝ) : Piece N :=
  realPower A * (P.f - innerPart P.R k)

lemma remainder_bound (P : Product M v) (hv : Calibrated v) (k : ℕ) (A : ℝ) :
    Cost (probe (M := M)) expo (A+(k+2)) (remainder P k A) :=
  (Cost.power _ _ A).mul (P.inner hv (fun p => p.q.hit_mem) k)

lemma near_surface (p : SectionPoint M) (fast : Bool) :
    ∀ᶠ z in 𝓝 p.origin, p.footAt z ∈ p.d.surface ∧ |p.depthAt fast z| < p.c.base.tube.R := by
  have hx : p.origin.1.1.2 ∈ region p.c.base.tube :=
    (p.c.base.tube.near p.c.base.valid p.q.surface).self_of_nhds
  have hr : |p.depthAt fast p.origin| < p.c.base.tube.R := by
    rw [depth_origin]; exact p.q.within.trans_lt p.c.base.tube.radius
  filter_upwards [continuousAt_fst.fst.snd.eventually ((region_open _).mem_nhds hx),
    ((depth_tame M fast).smooth p).continuousAt.abs.eventually (gt_mem_nhds hr)] with z hz hu
  exact ⟨foot_mem hz,hu⟩

lemma at_target (p : SectionPoint M) (z : Input N) (hy : p.footAt z ∈ p.d.surface)
    (fast : Bool) :
    (p.target fast z).2 = p.d.atR (p.footAt z) (p.depthAt fast z) := by
  change p.c.base.tube.X (p.footAt z,p.depthAt fast z) = _
  rw [Collar.X,(p.c.base.tube.base p.c.base.valid hy).2]


end Corner.Reading
