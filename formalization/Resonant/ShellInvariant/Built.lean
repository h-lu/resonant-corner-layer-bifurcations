module
public import Resonant.ShellInvariant.Borel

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

structure Built (v : Normal) (p : Field N) (U : Family N) where
  B : Layout ((shell N).mean p)
  W : Coeff N
  F : Coeff N
  inner : Tube v ((shell N).mean p) (sphere N) B.T W
  outer : B.Out F
  summed : Summed ((shell N).mean p) (B.approx W F) U
  fixed : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ g : E N ≃ₗᵢ[ℝ] E N, Fixed g univ p →
    Fixed g (shell N).closed (U h)

lemma Built.prelim (D : Built v p U) (hd : Geometry ((shell N).mean p)) :
    Preliminary ((shell N).mean p) D.B.T D.W U :=
  D.B.preliminary hd D.inner D.outer D.summed

lemma Built.reference (D : Built v p U) (hv : Calibrated v)
    (hd : Geometry ((shell N).mean p)) :
    Reference v ((shell N).mean p) (sphere N) U := by
  have hD := full_label (zero_set p)
  have hf := D.prelim hd
  exact ⟨hf.smooth,hf.flat,hf.weights hd D.inner,
    ⟨central D.B.T D.W,hf.expansion hd hD D.inner⟩,hf.composite hd hv hD D.inner⟩

lemma extend (hu : Fixed g (shell N).Ω u) (hc : ContinuousOn u (shell N).closed) :
    Fixed g (shell N).closed u := by
  have he : EqOn (u ∘ g) u (shell N).Ω := fun _ hx => hu _ hx
  have hh := he.of_subset_closure
    (hc.comp g.continuous.continuousOn (closed_map g)) hc subset_closure Subset.rfl
  exact fun _ hx => hh hx

lemma construct (hv : Calibrated v) (hd : Geometry ((shell N).mean p)) :
    ∃ U, Nonempty (Built v p U) := by
  obtain ⟨P⟩ := layout_exists hd
  obtain ⟨W,hw⟩ := tube_exists hd hv (full_label (zero_set p)) P.T
  obtain ⟨F,hF,hn⟩ := P.exists_out hd
  obtain ⟨f,hf,he⟩ := borel_fixed hd (P.full_control hd hw hF)
    (fun l _ hh => P.normal_approx hd W F hn l hh)
  refine ⟨f,⟨P,W,F,hw,hF,hf,?_⟩⟩
  filter_upwards [Zoom.smoothN hf.smooth] with h hh g hp
  exact extend (he g _ (approx_fixed hv hd hw hF hp) h)
    (fun x hx => (hh.2 x hx).continuousAt.continuousWithinAt)

end Corner.ShellInvariant
