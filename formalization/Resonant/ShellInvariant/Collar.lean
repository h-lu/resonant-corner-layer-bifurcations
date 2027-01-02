module
public import Resonant.ShellInvariant.Operator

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

lemma rim (g : E N ≃ₗᵢ[ℝ] E N) (hx : x ∈ sphere N) : g x ∈ sphere N :=
  unit_iff.mpr ((g.norm_map _).trans (unit_iff.mp hx))

lemma inside_map (g : E N ≃ₗᵢ[ℝ] E N) : MapsTo g (shell N).Ω (shell N).Ω := by
  intro x hx
  change 1/2 < ‖g x‖ ∧ ‖g x‖ < 3/2
  rw [g.norm_map]
  exact hx

lemma zero_set (p : Field N) : ((shell N).mean p).surface = sphere N := surface

lemma projected (hx : x ∈ region C) : C.π x ∈ sphere N :=
  (zero_set p) ▸ (foot_mem hx : C.π x ∈ ((shell N).mean p).surface)

lemma on_radius (hx : x ∈ region C) : C.ρ x = ‖x‖-1 := by
  obtain ⟨hi,_,_,_,he,ha,_⟩ := C.local_info x hx
  change 1/2 < ‖x‖ ∧ ‖x‖ < 3/2 at hi
  have hn : x ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [zero_set] at ha
  have hb : |C.ρ x| ≤ |‖x‖-1| := ha.trans_le
    ((infDist_le_dist_of_mem (direction_mem hn)).trans_eq (radial_dist hn))
  have hs : -1 < C.ρ x := by
    have ht : |‖x‖-1| < 1/2 := abs_lt.mpr (by constructor <;> linarith)
    linarith [(abs_lt.mp (hb.trans_lt ht)).1]
  have hj : ‖x‖ = 1+C.ρ x := (congrArg norm he).trans (radial_tube (projected hx) hs).1
  linarith

lemma collar_map (hd : Geometry ((shell N).mean p)) (g : E N ≃ₗᵢ[ℝ] E N) :
    MapsTo g (region C) (region C) := by
  intro x hx
  have hm : g (C.π x) ∈ ((shell N).mean p).surface := by
    rw [zero_set]
    exact rim g (projected hx)
  have h := (C.local_info _ hx).2.2.2.2
  have e : g x = ((shell N).mean p).atR (g (C.π x)) (C.ρ x) := by
    change g x = (shell N).atR _ _
    have he : x = (shell N).atR (C.π x) (C.ρ x) := h.1
    rw [atR (projected hx)] at he
    rw [atR (rim g (projected hx)),← g.map_smul,← he]
  rw [e]
  exact atR_mem hd hm (h.2.1.trans_lt hx)

lemma fixed_coord (hd : Geometry ((shell N).mean p)) (g : E N ≃ₗᵢ[ℝ] E N) :
    Fixed g (region C) C.ρ := by
  intro x hx
  rw [on_radius (collar_map hd g hx),on_radius hx,g.norm_map]

lemma unit_ratio (hd : Geometry ((shell N).mean p)) (hx : x ∈ region C) :
    RefBuild.ratio C x = 1 := by
  by_cases he : C.ρ x = 0
  · have hs : x ∈ sphere N := unit_iff.mpr (sub_eq_zero.mp ((on_radius hx).symm.trans he))
    rw [ratio_at hd C (show x ∈ ((shell N).mean p).surface by rwa [zero_set])]
    exact kappa hs
  · apply mul_right_cancel₀ he
    rw [← ratio_mul hd hx,one_mul,on_radius hx]
    rfl

lemma unit_scale (hd : Geometry ((shell N).mean p)) (hx : x ∈ region C) :
    cubeScale C x = 1 := by rw [cubeScale,unit_ratio hd hx,Real.one_rpow]

end Corner.ShellInvariant
