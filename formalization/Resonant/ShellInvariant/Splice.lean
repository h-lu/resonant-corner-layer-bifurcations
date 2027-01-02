module
public import Resonant.ShellInvariant.Outer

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

lemma sum_fixed (hr : Fixed g O ρ) (hw : ∀ i, Fixed g O (W i)) (l : ℕ) (h : ℝ) :
    Fixed g O (innerSum ρ W l h) := by
  intro x hx
  rw [innerSum,innerSum,hr x hx]
  exact congrArg (RefBuild.trunc l h) (funext fun i => congrFun (hw i x hx) _)

lemma inside_fixed (hv : Calibrated v) (hd : Geometry ((shell N).mean p))
    (hw : Tube v ((shell N).mean p) (sphere N) B.T W)
    (hp : Fixed g univ p) (l : ℕ) (h : ℝ) :
    Fixed g (region B.T) (B.insideSeq W l h) := by
  have hf := (hp.lap isOpen_univ).mono (subset_univ (region B.T))
  have hs := sum_fixed (fixed_coord hd g) (tube_fixed hv hd hw hf) l h
  intro x hx
  change p (g x) + _ = p x + _
  rw [hp x (mem_univ x),hs x hx]

lemma outside_fixed (hd : Geometry ((shell N).mean p)) (hw : B.Out W)
    (hp : Fixed g univ p) (l : ℕ) (h : ℝ) :
    Fixed g (core ((shell N).mean p)) (B.ext W l h) := by
  have hh := outer_fixed hd hw hp
  have hr := (rate_fixed p g).mono (subset_univ (core ((shell N).mean p)))
  have ht := (phase_fixed hd B g).mono (subset_univ (core ((shell N).mean p)))
  have hs := sum_fixed ht hh l (eps h)
  have hf : Fixed g (core ((shell N).mean p))
      (nextFlux (rate ((shell N).mean p)) (phase ((shell N).mean p) B.η) (W l)) :=
    ((hh l).at_time 0).flux (core_open hd) hr ht
  intro x hx
  simp only [Layout.ext,outside,Pi.add_apply,partialOuter,(mass_fixed hp) x (mem_univ x),
    hs x hx,correction,sample,terminal,wave,hf x hx,ht x hx]

lemma blend_fixed (hd : Geometry ((shell N).mean p)) (B : Layout ((shell N).mean p))
    (g : E N ≃ₗᵢ[ℝ] E N) : Fixed g univ B.blend := by
  intro x _
  by_cases hx : x ∈ region B.T
  · rw [Layout.blend,Layout.blend,ite_eq_left (collar_map hd g hx),ite_eq_left hx,
      fixed_coord hd g x hx]
  have hy : g x ∉ region B.T := fun hy => hx (by
    simpa only [g.symm_apply_apply] using collar_map hd g.symm hy)
  rw [Layout.blend,Layout.blend,ite_eq_right hy,ite_eq_right hx]

lemma approx_fixed (hv : Calibrated v) (hd : Geometry ((shell N).mean p))
    (hw : Tube v ((shell N).mean p) (sphere N) B.T W) (hf : B.Out F)
    (hp : Fixed g univ p) (l : ℕ) (h : ℝ) :
    Fixed g (shell N).Ω (B.approx W F l h) := by
  intro x hx
  simp only [Layout.approx,splice,Pi.add_apply,Pi.mul_apply,Pi.sub_apply,fixed,
    blend_fixed hd B g x (mem_univ x)]
  by_cases hy : ((shell N).mean p).q x = 0
  · have ht : x ∈ B.innerSet := ⟨subset_closure hx,
      (infDist_zero_of_mem (show x ∈ ((shell N).mean p).surface from
        ⟨subset_closure hx,hy⟩)).trans_le (B.pos hd).le⟩
    rw [(B.blend_one ht).eq_of_nhds,inside_fixed hv hd hw hp l h x (B.on_inner ht)]
    ring
  rw [outside_fixed hd hf hp l h x ⟨hx,hy⟩]
  by_cases ht : x ∈ region B.T
  · rw [inside_fixed hv hd hw hp l h x ht]
  rw [Layout.blend,ite_eq_right ht,zero_mul,zero_mul]

end Corner.ShellInvariant
