module
public import Resonant.ShellInvariant.Inner

@[expose] public noncomputable section
namespace Corner.ShellInvariant
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Shell
variable {g : E N ≃ₗᵢ[ℝ] E N} {u f : Field N} {B θ : ℝ} {M : ℕ}

open RefBuild NormalODE Outside
variable {O S K : Set (E N)} {Y : E N → Line} {ρ γ δ : Field N} {i j : ℕ}
  {W F : Coeff N} {T : Collar d} {P : Layout d}
variable {C : Collar ((shell N).mean p)} {B : Layout ((shell N).mean p)}

lemma closed_map (g : E N ≃ₗᵢ[ℝ] E N) :
    MapsTo g (shell N).closed (shell N).closed :=
  fun _ hx => map_mem_closure g.continuous hx (fun _ hy => inside_map g hy)

lemma frontier_map (g : E N ≃ₗᵢ[ℝ] E N) (hx : x ∈ frontier (shell N).Ω) :
    g x ∈ frontier (shell N).Ω := by
  rw [shell_open.frontier_eq] at hx ⊢
  refine ⟨closed_map g hx.1,fun h => hx.2 ?_⟩
  simpa only [g.symm_apply_apply] using inside_map g.symm h

lemma direction_map (g : E N ≃ₗᵢ[ℝ] E N) (x : E N) :
    direction (g x) = g (direction x) := by rw [direction,direction,g.norm_map,g.map_smul]

lemma normal_map (hd : Geometry ((shell N).mean p)) (g : E N ≃ₗᵢ[ℝ] E N)
    (hx : x ∈ frontier (shell N).Ω) :
    inward ((shell N).mean p) (g x) = g (inward ((shell N).mean p) x) := by
  have hy := frontier_map g hx
  rcases boundary hx with hi|hi
  · rw [inward_eq hd hx (Harmonic.inner_normal hx hi),
      inward_eq hd hy (Harmonic.inner_normal hy ((g.norm_map _).trans hi)),
      neg_neg,neg_neg,direction_map]
  · rw [inward_eq hd hx (Harmonic.outer_normal hx hi),
      inward_eq hd hy (Harmonic.outer_normal hy ((g.norm_map _).trans hi)),
      map_neg,direction_map]

lemma dist_le (hd : Geometry ((shell N).mean p)) (g : E N ≃ₗᵢ[ℝ] E N) (x : E N) :
    bdryDist ((shell N).mean p) (g x) ≤ bdryDist ((shell N).mean p) x := by
  obtain ⟨hy,he⟩ := foot_info hd x
  rw [he,← g.dist_map]
  exact infDist_le_dist_of_mem (frontier_map g hy)

lemma dist_eq (hd : Geometry ((shell N).mean p)) (g : E N ≃ₗᵢ[ℝ] E N) (x : E N) :
    bdryDist ((shell N).mean p) (g x) = bdryDist ((shell N).mean p) x := by
  refine (dist_le hd g x).antisymm ?_
  simpa only [g.symm_apply_apply] using dist_le hd g.symm (g x)

lemma coordinates (hd : Geometry ((shell N).mean p)) (g : E N ≃ₗᵢ[ℝ] E N)
    (hx : bdryDist ((shell N).mean p) x < B.a) :
    coords ((shell N).mean p) (g x) =
      (g (foot ((shell N).mean p) x),depth ((shell N).mean p) x) := by
  obtain ⟨he,ha⟩ := foot_ray hd x
  have hy := (foot_info hd x).1
  have ht := (B.wall.local_data _ (frontier_map g hy) _ (ha.trans_lt hx)).1
  rw [ray,normal_map hd g hy,← g.map_smul,← g.map_add,← ray,← he] at ht
  exact ht

end Corner.ShellInvariant
