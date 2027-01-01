module
public import Resonant.ShellFree.Invariance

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

def outer (N : ℕ) : Set (E N) := {x | 13/10 < ‖x‖ ∧ ‖x‖ < 14/10}

def Distinguishes (p : Field N) :=
  ∀ g : E N ≃ₗᵢ[ℝ] E N, (∀ x ∈ outer N, p (g x) = p x) → ∀ x, g x = x

lemma outer_mem (hx : x ∈ outer N) : x ∈ (shell N).Ω := by
  obtain ⟨hl,hu⟩ := hx
  exact ⟨by linarith,by linarith⟩

lemma outer_map (g : E N ≃ₗᵢ[ℝ] E N) (hx : x ∈ outer N) : g x ∈ outer N := by
  change 13/10 < ‖g x‖ ∧ ‖g x‖ < 14/10
  rw [g.norm_map]
  exact hx

lemma radius (hx : x ∈ (shell N).strip) : 4/5 < ‖x‖ ∧ ‖x‖ < 6/5 := by
  obtain ⟨y,hy,r,⟨hl,hu⟩,rfl⟩ := hx
  rw [surface] at hy
  change -(1/5:ℝ) < r at hl
  change r < 1/5 at hu
  rw [(radial_tube hy (by linarith : -1 < r)).1]
  constructor <;> linarith

lemma outer_positive (hm : Member ((shell N).mean p) B M θ h u) (hx : x ∈ outer N) :
    0 < u x - p x := by
  have h₁ := hx.1
  have hs : x ∉ (shell N).strip := fun h => by linarith [(radius h).2]
  have he := hm.2.2.2.2 x ⟨subset_closure (outer_mem hx),hs⟩
  change |u x - (p x + |‖x‖-1|)| ≤ |‖x‖-1|/2 at he
  rw [abs_of_pos (by linarith : 0 < ‖x‖-1)] at he
  linarith [(abs_le.mp he).1]

lemma outer_agree (hm : Member ((shell N).mean p) B M θ h u)
    (hu : ∀ x ∈ (shell N).Ω, u (g x) = u x) (hx : x ∈ outer N) : p (g x) = p x := by
  have h₁ := hm.1.2.2 x (outer_mem hx)
  have h₂ := hm.1.2.2 (g x) (outer_mem (outer_map g hx))
  simp only [F,Data.mean,shell,g.norm_map,lap_symmetry g hu (outer_mem hx),hu x (outer_mem hx)] at h₁ h₂
  have he : (u (g x) - p (g x))^2 = (u x - p x)^2 := by
    rw [hu _ (outer_mem hx)]
    linarith
  have ht := (sq_eq_sq₀ (outer_positive hm (outer_map g hx)).le (outer_positive hm hx).le).mp he
  rw [hu _ (outer_mem hx)] at ht
  linarith

lemma free_pair (hp : Distinguishes p) : FreePair ((shell N).mean p) :=
  fun g hg => hp g fun x hx => (hg x (subset_closure (outer_mem hx))).1

theorem free_solution (hN : 2 ≤ N) (hp : Distinguishes p)
    (hm : Member ((shell N).mean p) B M θ h u) : FreeSolution ((shell N).mean p) u := by
  have he : ∀ g : E N ≃ₗᵢ[ℝ] E N, (∀ x ∈ (shell N).Ω, u (g x) = u x) → ∀ x, g x = x :=
    fun g hg => hp g fun _ hx => outer_agree hm hg hx
  exact ⟨fun g hg => he g (fun x hx => hg x (subset_closure hx)),no_radial hN he⟩

end Corner.ShellFree
