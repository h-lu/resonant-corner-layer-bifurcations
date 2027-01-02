module
public import Resonant.Folds.Jets

@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}
variable {φ : Field N} {μ : ℝ} {z : X B}
variable {K U : Set (E N)}
variable {p p' : Y B} {r : X B} {b : ℝ}
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {R : ℝ} {π : Z →L[ℝ] X B} {O : Set Z} {c : Z}


def allowed (B : Base N) (K : Set (E N)) := {z : X B | ∀ y ∈ K, ‖z‖ < |B.d.q y|/2}

lemma allowed_iff (hf : Smooth B.d.closed f) : restricted B hf ∈ allowed B K ↔
    ∀ x ∈ B.d.closed, ∀ y ∈ K, |f x| < |B.d.q y|/2 := by
  constructor
  · intro h x hx y hy
    have hn := (restricted B hf).norm_coe_le_norm ⟨x,hx⟩
    rw [Real.norm_eq_abs] at hn
    exact hn.trans_lt (h y hy)
  · intro h y hy
    have hs : 0 < |B.d.q y|/2 := by
      obtain ⟨x,hx⟩ := B.ok.2.1.2.2.1.nonempty
      exact (abs_nonneg _).trans_lt (h x (subset_closure hx) y hy)
    rw [ContinuousMap.norm_lt_iff _ hs]
    intro x
    rw [Real.norm_eq_abs]
    exact h x x.2 y hy

lemma open_allowed (hK : TestBall B.d K) : IsOpen (allowed B K) := by
  obtain ⟨c,r,hr,h⟩ := hK.1
  have hk : IsCompact K := h.symm ▸ isCompact_closedBall c r
  have hn : K.Nonempty := ⟨c,by rw [h]; exact mem_closedBall_self hr.le⟩
  have hc : ContinuousOn (fun y => |B.d.q y|/2) K := by
    intro y hy
    exact (B.ok.gap_smooth y (subset_closure (hK.2 hy).1)).continuousAt.abs.continuousWithinAt.div_const _
  obtain ⟨y,hy,hmin⟩ := hk.exists_isMinOn hn hc
  have he : allowed B K = {z : X B | ‖z‖ < |B.d.q y|/2} := by
    ext z
    exact ⟨fun h => h y hy,fun h _ ht => lt_of_lt_of_le h (hmin ht)⟩
  rw [he]
  exact isOpen_lt continuous_norm continuous_const

lemma patch_allowed (hK : TestBall B.d K) (hz : z ∈ allowed B K) : Patch z (interior K) := by
  refine ⟨isOpen_interior,fun _ hx => (hK.2 (interior_subset hx)).1,?_,?_⟩
  · obtain ⟨x,r,hr,he⟩ := hK.1
    rw [he]
    exact ⟨x,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds x hr)⟩
  · intro x hx hn
    have h := (z.norm_coe_le_norm x).trans_lt (hz x (interior_subset hx))
    change B.d.q x + z x = 0 at hn
    rw [Real.norm_eq_abs,show z x = -B.d.q x by linarith,abs_neg] at h
    linarith [abs_nonneg (B.d.q x)]

lemma lift_good (ht : Covers π (interior K)) (hK : TestBall B.d K) (hR : 0 < R)
    (hc : π c ∈ allowed B K) {ε : ℝ} (hε : 0 < ε) :
    ∃ d, π d ∈ allowed B K ∧ joint R (π d) ∧ dist d c < ε := by
  have ho := (open_allowed hK).preimage π.continuous
  have hh := dense_joint ht hR ho (fun _ h => patch_allowed hK h) (show c ∈ _ from hc)
  obtain ⟨d,⟨hd,hd'⟩,he⟩ := Metric.mem_closure_iff.mp hh ε hε
  exact ⟨d,hd,hd',by rwa [dist_comm]⟩

def stage (B : Base N) (K : Set (E N)) (R : ℝ) : Set (Field N) :=
  {f | ∃ hf : f ∈ Changes B.d K, joint R (restricted B hf.1)}

lemma open_stage (hR : 0 < R) (hf : f ∈ stage B K R) :
    ∃ l : ℕ, ∃ ε > 0, ∀ g ∈ Changes B.d K, Close B.d l ε g f → g ∈ stage B K R := by
  obtain ⟨hf,hg⟩ := hf
  obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp (open_joint B hR) _ hg
  refine ⟨0,δ,hδ,fun g hg' hc => ⟨hg',hs ?_⟩⟩
  exact close_dist hδ (fun _ hx => (hg'.1 _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => (hf.1 _ hx).continuousAt.continuousWithinAt) hc


end Corner.Folds

