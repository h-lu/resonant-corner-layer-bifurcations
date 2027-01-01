module
public import Resonant.ShellFree.Marker
public import Resonant.Shell.Seed
public import Resonant.Reference.Gate

@[expose] public noncomputable section
namespace Corner.ShellFree
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}

def marked (N k : ℕ) (I : ℝ) (χ : Line) (a : ℝ) : Field N :=
  seed N k I χ + a • mark

lemma marked_smooth (hs : SeedOK v N k I χ) : Smooth (shell N).closed (marked N k I χ a) :=
  fun _ hx => (seed_smooth hs.2.2.2.2.1 _ hx).add (contDiffAt_const.smul (smooth _ hx))

lemma marked_jets (hs : SeedOK v N k I χ) :
    SphereJets v ((shell N).mean (marked N k I χ a)) k I χ := by
  refine ⟨hs,full_label surface,fun _ _ _ => rfl,fun y hy j => ?_⟩
  have he : marked N k I χ a =ᶠ[𝓝 y] seed N k I χ := by
    filter_upwards [(continuous_norm.continuousAt (x := y)).eventually
      (gt_mem_nhds (show ‖y‖ < 13/10 by rw [unit_iff.mp hy]; norm_num))] with x hx
    have hn : x ∉ outer N := fun h => hx.not_ge h.1.le
    simp [marked,off hn]
  exact ((InnerProductSpace.laplacian_congr_nhds he).iteratedFDeriv ℝ j).eq_of_nhds

lemma seed_zero (hc : Cut χ (1/4)) (hx : 1/4 ≤ |‖x‖ - 1|) : seed N k I χ x = 0 := by
  simp [seed,RefBuild.cut_off hc hx]

def Shared (p q : Field N) (r : ℝ) :=
  EqOn p q ((shell N).closed \ (shell N).tube (sphere N) (Ioo 0 r))

lemma tube_bounds (hr : r < 1/5) (hx : x ∈ (shell N).tube (sphere N) (Ioo 0 r)) :
    1 < ‖x‖ ∧ ‖x‖ < 6/5 := by
  obtain ⟨y,hy,t,⟨ht,ht'⟩,rfl⟩ := hx
  rw [(radial_tube hy (by linarith : -1 < t)).1]
  constructor <;> linarith

lemma agrees (h : Shared p q r) (hr : r < 1/5) (hx : x ∈ (shell N).closed)
    (hs : ‖x‖ ≤ 1) : p x = q x := h ⟨hx,fun hm => hs.not_gt (tube_bounds hr hm).1⟩

lemma read_mark (h : Shared p (marked N k I χ a) r) (hr : r < 1/5)
    (hc : Cut χ (1/4)) (ha : a ≠ 0) : Distinguishes p := by
  apply distinguishes ha
  intro x hx
  have hn := hx.1
  have ht : x ∉ (shell N).tube (sphere N) (Ioo 0 r) :=
    fun hh => by linarith [(tube_bounds hr hh).2]
  change p x = _
  rw [h ⟨subset_closure (outer_mem hx),ht⟩,marked,Pi.add_apply,seed_zero hc,zero_add]
  exact le_trans (by linarith) (le_abs_self _)

lemma boundary_zero (h : Shared p (marked N k I χ a) r) (hr : r < 1/5)
    (hc : Cut χ (1/4)) :
    ∃ O, IsOpen O ∧ frontier (shell N).Ω ⊆ O ∧ EqOn p 0 (O ∩ (shell N).closed) := by
  let O := {x : E N | ‖x‖ < 3/4} ∪ {x : E N | 14/10 < ‖x‖}
  refine ⟨O,(isOpen_lt continuous_norm continuous_const).union
    (isOpen_lt continuous_const continuous_norm),?_,?_⟩
  · intro x hx
    rcases boundary hx with hf|hf
    · left; change ‖x‖ < _; linarith
    right; change _ < ‖x‖; linarith
  rintro x ⟨hx,hx'⟩
  change ‖x‖ < 3/4 ∨ 14/10 < ‖x‖ at hx
  have hn : x ∉ outer N := by rintro ⟨h₁,h₂⟩; rcases hx with _|_ <;> linarith
  have ht : x ∉ (shell N).tube (sphere N) (Ioo 0 r) := by
    intro hh
    obtain ⟨h₁,h₂⟩ := tube_bounds hr hh
    rcases hx with _|_ <;> linarith
  have hu : 1/4 ≤ |‖x‖-1| := by
    rw [le_abs]
    rcases hx with _|_
    · right; linarith
    left; linarith
  rw [h ⟨hx',ht⟩,marked,Pi.add_apply,seed_zero hc hu,Pi.smul_apply,off hn,smul_zero,add_zero]
  rfl

end Corner.ShellFree
