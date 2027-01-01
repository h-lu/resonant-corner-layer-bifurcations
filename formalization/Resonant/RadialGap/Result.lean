module
public import Resonant.RadialGap.Exterior

@[expose] public noncomputable section
namespace Corner.RadialGap
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}
open ShellRadial
variable {φ η : Line} {j : ℕ}
open RadialGround
variable {δ ε M C : ℝ} {κ : Line → ℝ}
open Compression
variable {δ' : ℝ}

lemma raise_energy (hN : 2 ≤ N) (hh : 0 < h) (hc : ContinuousOn V₀ band)
    (hf : Profile f) (hL : 0 ≤ L) :
    ShellRadial.energy N h 0 V₀ f ≤ ShellRadial.energy N h L V₀ f := by
  rw [energy_formula hN hh hc hf,energy_formula hN hh hc hf]
  apply add_le_add_left
  apply rad_mono N ((potential_cont hc 0).mul (hf.cont.mul hf.cont))
    ((potential_cont hc L).mul (hf.cont.mul hf.cont))
  intro r _
  apply mul_le_mul_of_nonneg_right _ (mul_self_nonneg _)
  unfold RadialGround.potential
  gcongr

lemma barrier (hN : 2 ≤ N) (hv : Calibrated v) (hχ : Cut χ (shell N).r₀)
    (hu : Counting.Lower (shell N) R c C h) (hV : radialPotential (R h) h V₀)
    (hc : ContinuousOn V₀ band) (hw : w ∈ sphere N) (hh : h*(C+δ) ≤ c/5) (hd : 0 < δ)
    (hb : NormalGap.Coercive v (shell N) (sphere N) R χ δ h) (hL : 0 ≤ L) :
    Barrier N h L V₀ δ (test v χ h w) := by
  refine ⟨fun _ _ hf hg a => test_linear hv hχ h w hf hg a,?_⟩
  intro f hf he
  apply le_trans _ (raise_energy hN hu.pos hc hf hL)
  rw [← sub_nonneg,← excess_eq hN hu.pos hc hf]
  apply le_trans _ (compare_center hu hV hc hw hh hf)
  rw [center_eq hu hw hV hf]
  have hf' := local_shift N hf
  apply le_trans _ (hb _ (sphere_sub hw) _ hf' (fun _ => he) δ le_rfl)
  exact mul_nonneg hd.le (add_nonneg
    (NormalGap.energy_nonneg hu.geom (sphere_sub hw) h _)
    (NormalGap.mass_nonneg hu.geom (sphere_sub hw) _))

theorem uniform (hN : 2 ≤ N) (hv : Calibrated v)
    (hu : Reference v (shell N) (sphere N) R) :
    ∃ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ V : Line,
      radialPotential (R h) h V → ContinuousOn V band →
      ∃ κ, ∀ L ≥ 0, Barrier N h L V δ κ := by
  obtain ⟨η,hη⟩ := RefBuild.gate_exists (a := (1:ℝ)/20) (b := 1/10)
    (by norm_num) (by norm_num)
  have hχ := Velocity.cutoff (d := shell N) (by norm_num : (0:ℝ) < 1/20) hη
    (by norm_num [shell])
  obtain ⟨δ,hd,hb⟩ := NormalGap.coercivity hv (geometry hN) (full_label surface) hu hχ
  obtain ⟨c,hc,C,_,hz⟩ := Counting.lower (geometry hN) hu.1 hu.2.2.1
  refine ⟨δ,hd,?_⟩
  filter_upwards [hb,hz,NormalGap.tiny_mul (show 0 < c/5 by positivity) (C+δ)]
    with h hb hz hh V hV hcont
  exact ⟨_,fun _ hL => barrier hN hv hχ.cut hz hV hcont (pole_mem (by omega)) hh hd hb hL⟩


end Corner.RadialGap
