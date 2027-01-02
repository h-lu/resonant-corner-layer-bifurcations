module
public import Resonant.ShellInvariant.Built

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

lemma seed_fixed (hg : g (pole N) = pole N) (k : ℕ) (I : ℝ) (χ : Line) :
    Fixed g univ (seed N k I χ) := by
  intro x _
  have he : inner ℝ (pole N) (g x) = inner ℝ (pole N) x := by
    simpa only [hg] using g.inner_map_map (pole N) x
  simp only [seed,quadrupole,g.norm_map,he]

lemma radial (D : Built v (0 : Field N) R) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ (shell N).closed, ∀ y ∈ (shell N).closed,
      ‖x‖ = ‖y‖ → R h x = R h y := by
  filter_upwards [D.fixed] with h hh x hx y _ he
  let g := (Submodule.span ℝ ({x-y} : Set (E N)))ᗮ.reflection
  exact (hh g (fun _ _ => rfl) x hx).symm.trans (congrArg (R h) (Submodule.reflection_sub he))

lemma axial (D : Built v (seed N k I χ) U) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ g : E N ≃ₗᵢ[ℝ] E N, g (pole N) = pole N →
      Fixed g (shell N).closed (Z (seeded N k I χ) U h) := by
  filter_upwards [D.fixed] with h hh g hg x hx
  change 2 * (U h (g x) - seed N k I χ (g x)) / h = 2 * (U h x - seed N k I χ x) / h
  rw [hh g (seed_fixed hg k I χ) x hx,seed_fixed hg k I χ x (mem_univ _)]

lemma references (hN : 2 ≤ N) (hv : Calibrated v) (hs : SeedOK v N k I χ) :
    ∃ U R, Nonempty (Built v (seed N k I χ) U) ∧ Nonempty (Built v (0 : Field N) R) ∧
      Reference v (seeded N k I χ) (seeded N k I χ).surface U ∧
      Reference v (shell N) (sphere N) R ∧
      (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ (shell N).closed, ∀ y ∈ (shell N).closed,
        ‖x‖ = ‖y‖ → R h x = R h y) := by
  obtain ⟨U,⟨D⟩⟩ := construct hv (seed_geometry hN hs)
  obtain ⟨R,⟨E⟩⟩ := construct (p := (0 : Field N)) hv (geometry hN)
  rw [seed_surface]
  exact ⟨U,R,⟨D⟩,⟨E⟩,D.reference hv (seed_geometry hN hs),E.reference hv (geometry hN),radial E⟩

open ShellRadial
def potential (R : Family N) (h r : ℝ) : ℝ := 2 * R h (r • pole N) / h

lemma radial_potential (hN : 2 ≤ N) (hv : Calibrated v) (D : Built v (0 : Field N) R) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), radialPotential (R h) h (potential R h) ∧
      ContinuousOn (potential R h) ShellRadial.band := by
  have hp := Harmonic.pole_mem (N := N) (by omega)
  filter_upwards [radial D,Zoom.smoothN (D.reference hv (geometry hN)).1] with h hh hr
  constructor
  · intro x hx
    rw [potential,hh x hx _ (scale_closed hp (closed_bounds hx))]
    rw [norm_smul,Real.norm_of_nonneg (norm_nonneg x),unit_iff.mp hp,mul_one]
  · intro r hr'
    exact (((hr.2 _ (scale_closed hp hr')).continuousAt.comp
      (f := fun t : ℝ => t • pole N) (continuousAt_id.smul continuousAt_const)).const_mul
        (2:ℝ) |>.div_const h).continuousWithinAt

lemma systems (hN : 3 ≤ N) (hv : Calibrated v) (D : Built v (0 : Field N) R) :
    ∃ δ > 0, ∀ᶠ h in 𝓝[>] (0:ℝ),
      Nonempty (ShellLevels.System N h (R h) (potential R h) δ) := by
  obtain ⟨δ,hδ,he⟩ := ShellLevels.systems hN hv (show Reference v (shell N) (sphere N) R from
    D.reference hv (geometry (by omega)))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he,radial_potential (by omega) hv D] with h hh hp
  exact hh _ hp.1 hp.2

end Corner.ShellInvariant
