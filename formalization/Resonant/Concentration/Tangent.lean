module
public import Resonant.Concentration.Limit

@[expose] public noncomputable section
namespace Corner.Concentration
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {n : ℕ} {z u w : E N} {a b M R K L t ε : ℝ} {S : Set (E N)}
    {f g φ : Field N} {U : Family N}
open Physical Counting
variable {c A B : ℝ}
open Outside Virial RefBuild
variable {T : Collar d} {v : Normal} {D : Set (E N)}
open Zoom Flatten
variable {ι : Type} {𝓕 : Ultrafilter ι} {b₀ X : ι → E N}
    {H eig : ι → ℝ} {ψ : ι → Field N} {w₀ : E N}

def position (X : ι → E N) (H : ι → ℝ) (p : ι × E N) := X p.1 + H p.1 • p.2

def relative (b₀ X : ι → E N) (H : ι → ℝ) (p : ι × E N) :=
  offset (H p.1) (b₀ p.1) (X p.1) + p.2

lemma grad_sample (φ : Field N) (b x : E N) (h c : ℝ) :
    gradient (fun z => c * Zoom.zoom b h φ z) x =
      c • h • gradient φ (b+h • x) := by
  apply ext_inner_right ℝ
  intro u
  rw [inner_gradient_left,fd_mul,fd_zoom,smul_apply,smul_apply,real_inner_smul_left,
    real_inner_smul_left,inner_gradient_left]
  rfl

def localSlope (T : Collar d) (b₀ X : ι → E N) (H : ι → ℝ) (ψ : ι → Field N) (p : ι × E N) :=
  proj (gradient T.ρ (position X H p)) (gradient (magnify b₀ X H ψ p.1) (relative b₀ X H p))

lemma slope_sq (p : ι × E N) (hh : 0 < H p.1) (hx : position X H p ∈ band d) :
    ‖localSlope T b₀ X H ψ p‖^2 =
      side T (H p.1) (ψ p.1) (position X H p) / ψ p.1 (X p.1)^2 := by
  rw [side,indicator_of_mem hx,localSlope,Virial.tangent]
  unfold magnify Zoom.sample
  rw [grad_sample,relative,translate hh]
  rw [map_smul,map_smul,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,
    Real.norm_eq_abs,sq_abs,sq_abs,inv_pow,div_eq_inv_mul]
  rfl

lemma neighborhood (hd : Geometry d) (hy : y ∈ d.surface) : band d ∈ 𝓝 y := by
  filter_upwards [hd.isOpen.mem_nhds (hd.surface_subset hy),ball_mem_nhds y hd.tube.1] with x hx hh
  exact ⟨subset_closure hx,(infDist_le_dist_of_mem hy).trans (mem_ball.mp hh).le⟩

variable (P : Blowup 𝓕 d v D U T b₀ X H eig ψ y w₀ M R L)
include P

lemma Blowup.place (z : E N) :
    Tendsto (position X H) ((𝓕 : Filter ι) ×ˢ 𝓝 (z-w₀)) (𝓝 y) := by
  have ht := (P.view.moved P.center).congr'
    (f₂ := X) (P.view.pos.mono fun i hi => back hi (X i) (b₀ i))
  simpa only [zero_smul,add_zero] using!
    (ht.comp (tendsto_fst (g := 𝓝 (z-w₀)))).add
      ((P.view.zero.comp tendsto_fst).smul tendsto_snd)

lemma Blowup.slope (z : E N) :
    Tendsto (localSlope T b₀ X H ψ) ((𝓕 : Filter ι) ×ˢ 𝓝 (z-w₀))
      (𝓝 (proj (d.normal y) (gradient (limF 𝓕 (magnify b₀ X H ψ)) z))) := by
  have hr : Tendsto (relative b₀ X H) ((𝓕 : Filter ι) ×ˢ 𝓝 (z-w₀)) (𝓝 z) := by
    simpa only [add_sub_cancel] using! (P.center.comp (tendsto_fst (g := 𝓝 (z-w₀)))).add tendsto_snd
  have hf := P.jets.tendL tendsto_fst hr
  rw [← (P.jets.deriv z).fderiv] at hf
  have hg := ((InnerProductSpace.toDual ℝ (E N)).symm.continuous.tendsto _).comp hf
  have hy := band_region T (mem_of_mem_nhds (neighborhood P.geom P.view.base))
  have hn := (normal_reg' hy).continuousAt.tendsto.comp (P.place z)
  rw [normal_distance P.geom hy,(T.base P.geom P.view.base).2] at hn
  exact hg.sub ((hn.inner (𝕜 := ℝ) hg).smul hn)

end Corner.Concentration
