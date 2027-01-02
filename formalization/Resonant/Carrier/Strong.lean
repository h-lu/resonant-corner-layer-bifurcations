module
public import Resonant.Carrier.Radial

@[expose] public noncomputable section
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}


def Strong (v : Normal) (M : Cylinder) (h : ℝ) (f w : Wave) :=
  ∀ z x, (2*v.lower z:ℝ) * w z x = dz (dz w) z x + ((h*M.ρ)^2:ℝ) * dx (dx w) z x + f z x

lemma Strong.add {f' w' : Wave}
    (hw : rapidWave w) (hw' : rapidWave w') (he : Strong v M h f w) (he' : Strong v M h f' w') :
    Strong v M h (f+f') (w+w') := by
  have hz {f g : Wave} (hf : rapidWave f) (hg : rapidWave g) :
      dz (f+g) = dz f + dz g :=
    funext fun z => funext fun x => ((has_dz hf z x).add (has_dz hg z x)).deriv
  have hx {f g : Wave} (hf : rapidWave f) (hg : rapidWave g) :
      dx (f+g) = dx f + dx g :=
    funext fun z => funext fun x => ((has_dx hf z x).add (has_dx hg z x)).deriv
  intro z x
  rw [hz hw hw',hx hw hw',hz (dz_rapid hw) (dz_rapid hw'),hx (dx_rapid hw) (dx_rapid hw')]
  simp only [Pi.add_apply,mul_add,he z x,he' z x]
  ring

lemma Strong.apply (hs : S.L.potential = v.lower) (hf : rapidWave f) (hw : rapidWave w)
    (he : Strong v M h f w) (hu : rapidWave u) :
    core S M h hu hw = bracket u f := by
  have hu' := lifted S hu
  have hw' := lifted S hw
  have h₁ := Strip.Integrates.central_int M h hu' hw'
  have hz := (read (Meridian.mem (dz_rapid hw)))
  have hx := (read (Meridian.mem (dx_rapid hw)))
  have hz' := read (Meridian.mem (dz_rapid (dz_rapid hw)))
  have hx' := read (Meridian.mem (dx_rapid (dx_rapid hw)))
  have hy := read (Meridian.mem hf)
  have h₃ := (((Strip.Integrates.factor hu'.z hz).add ((Strip.Integrates.factor hu'.x hx).mul (((h*M.ρ)^2:ℝ):ℂ))).add
    (((Strip.Integrates.factor hu'.val hz').add ((Strip.Integrates.factor hu'.val hx').mul (((h*M.ρ)^2:ℝ):ℂ))).add (Strip.Integrates.factor hu'.val hy)))
  have h₄ := h₃.congr (ψ := fun p => Strip.polar (Strip.flat S M h p)
    (Strip.triple (waveJet u) p) (Strip.triple (waveJet w) p)) (by
      intro p
      rw [Strip.polar_flat]
      change sesq (dz u p.1 p.2) (dz w p.1 p.2) +
        ((h*M.ρ)^2:ℝ) * sesq (dx u p.1 p.2) (dx w p.1 p.2) + (Strip.linear S p:ℂ)*sesq (u p.1 p.2) (w p.1 p.2) = _
      simp only [Strip.linear,hs,sesq,waveJet]
      rw [mul_left_comm _ _ (w _ _),he]
      ring)
  have h₅ := h₁.eq.symm.trans h₄.eq
  rw [hu'.z.scalar hz,hu'.x.scalar hx,hu'.val.scalar hz',hu'.val.scalar hx',hu'.val.scalar hy] at h₅
  rw [FlatForm.core,h₅,div_eq_iff period_ne]
  simp only [waveJet]
  linear_combination (period:ℂ) * parts_z hu (dz_rapid hw) +
    (period:ℂ)*(((h*M.ρ)^2:ℝ):ℂ) * parts_x hu (dx_rapid hw)


end Corner.Carrier
