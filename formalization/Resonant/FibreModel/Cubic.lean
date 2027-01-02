module
public import Resonant.FibreModel.Carrier
public import Resonant.CubicDecay.Symbol
public import Resonant.CubicDecay.Product
public import Resonant.CubicDecay.Triple
public import Resonant.CubicDecay.Expansion
public import Resonant.CubicDecay.Identity

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.CubicDecay.Symbol
namespace Corner.CubicDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}
open SupWave
variable {N : ι → ℕ} {Y : ι → Strip.Field} {P : Strip.Field}
  {X : ι → ℂ} {W : ι → Wave} {d : ℕ}

lemma axial_value (M : Cylinder) (h z x : ℝ) :
    blend M h (Band.axial_src M) (z,x) = FibreMultiplier.value M h z x := by
  rw [blend,Band.axial_src_zero]
  simp only [FibreMultiplier.value,Band.axial_src,Band.bval,Band.uval,Function.comp_apply,Function.uncurry_apply_pair,
    Band.physical,FibreMultiplier.base]
  rw [mul_right_comm h z,mul_assoc (switch M h z)]
end Corner.CubicDecay

-- Fibre-weighted version of Resonant.CubicDecay.Product
namespace Corner.CubicDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}
open SupWave
variable {N : ι → ℕ} {Y : ι → Strip.Field} {P : Strip.Field}
  {X : ι → ℂ} {W : ι → Wave} {d : ℕ}

lemma axial_multiplier (hd : Strip.Valid M h) : Words.Multiplier (blend M h (Band.axial_src M)) := by
  have hi := ((FibreMultiplier.inside hd.toFrame h).mul
    ((hd.vb.pow 2).div hd.vu (fun _ hp => (hd.valU_pos hp).ne'))).sub hd.axial_nzero_in
  have he : blend M h (Band.axial_src M) =
      (fun p => FibreMultiplier.leading M p.2) + Strip.mask M h
        (fun p => FibreMultiplier.coeff M (Strip.radius M h p) p.2 *
          ((Strip.valB M h p)^2 / Strip.valU M h p) - FibreMultiplier.leading M p.2) := by
    funext p
    rw [← Prod.mk.eta (p := p),axial_value]
    simp only [FibreMultiplier.value,Pi.add_apply,Strip.mask,Strip.valB,Strip.valU,Strip.radius]
    ring
  refine ⟨by rw [he]; exact (hd.axial_nzero_smooth.comp contDiff_snd).add (hi.masked hd).smooth,?_⟩
  intro f hf
  have he' : Strip.asWave (blend M h (Band.axial_src M)) * f =
      fun z x => (FibreMultiplier.value M h z x : ℂ) * f z x := by
    funext z x
    simp [Strip.asWave,axial_value]
  rw [he']
  exact hd.axial_mult_rapid hf

lemma Slow.axial_source (hf : Slow R F) (hm : ModelSmooth M) :
    Slow R (fun i => Carrier.axial_mult M (R.h i) (F i)) := by
  have h := product hm (Band.axial_src_smooth (Strip.frame hm))
    ((R.down.eventually (Strip.valid hm)).mono fun _ hi => axial_multiplier hi) hf
  simp only [Strip.asWave,axial_value,Pi.mul_def] at h
  exact h
end Corner.CubicDecay

-- Fibre-weighted version of Resonant.CubicDecay.Triple
namespace Corner.CubicDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}
open SupWave
variable {N : ι → ℕ} {Y : ι → Strip.Field} {P : Strip.Field}
  {X : ι → ℂ} {W : ι → Wave} {d : ℕ}

def axial_tri (M : Cylinder) (h : ℝ) (f g w : Wave) := bracket (star f) (Carrier.axial_mult M h (g*w))

lemma axial_cycle (M : Cylinder) (h : ℝ) (f g w : Wave) : axial_tri M h f g w = axial_tri M h g w f := by
  unfold axial_tri bracket
  congr 1
  funext z x
  simp only [Carrier.axial_mult,Pi.star_apply,star_star,Pi.mul_apply]
  ring

lemma axial_mirror (M : Cylinder) (h : ℝ) (f g w : Wave) :
    axial_tri M h (star f) (star g) (star w) = conj (axial_tri M h f g w) := by
  have hm : Carrier.axial_mult M h (star g * star w) = star (Carrier.axial_mult M h (g*w)) := by
    funext z x
    simp [Carrier.axial_mult,star_mul,mul_comm]
  rw [axial_tri,hm,Packets.bracket_star,axial_tri]

lemma axial_linear (hd : Strip.Valid M h) (hf : rapidWave f) (hg : rapidWave g)
    (hw : rapidWave w) (hu : rapidWave u) :
    axial_tri M h f g (w+u) = axial_tri M h f g w + axial_tri M h f g u := by
  have hm : Carrier.axial_mult M h (g*(w+u)) = Carrier.axial_mult M h (g*w) + Carrier.axial_mult M h (g*u) := by
    funext z x
    simp [Carrier.axial_mult,mul_add]
  rw [axial_tri,hm]
  exact Quartic.bracket_add (star_rapid hf) (hd.axial_mult_rapid (mul_rapid hg hw))
    (hd.axial_mult_rapid (mul_rapid hg hu))

lemma axial_scaled (hd : Strip.Valid M h) (hf : rapidWave f) (hg : rapidWave g)
    (hw : rapidWave w) (α : ℂ) :
    axial_tri M h f g (α • w) = α * axial_tri M h f g w := by
  have hm : Carrier.axial_mult M h (g*(α • w)) = α • Carrier.axial_mult M h (g*w) := by
    funext z x
    simp only [Carrier.axial_mult,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [axial_tri,hm]
  exact Quartic.bracket_mul (star_rapid hf) (hd.axial_mult_rapid (mul_rapid hg hw)) α

lemma axial_scale_three (hd : Strip.Valid M h) (hf : rapidWave f) (hg : rapidWave g)
    (hw : rapidWave w) (α β γ : ℂ) :
    axial_tri M h (α • f) (β • g) (γ • w) = γ * (α * (β * axial_tri M h f g w)) := by
  rw [axial_scaled hd (smul_rapid hf _) (smul_rapid hg _) hw,axial_cycle,
    axial_scaled hd (smul_rapid hg _) hw hf,axial_cycle M h (β • g),
    axial_scaled hd hw hf hg,axial_cycle M h w f g]
end Corner.CubicDecay

-- Fibre-weighted version of Resonant.CubicDecay.Expansion
namespace Corner.CubicDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}
open SupWave
variable {N : ι → ℕ} {Y : ι → Strip.Field} {P : Strip.Field}
  {X : ι → ℂ} {W : ι → Wave} {d : ℕ}

lemma axial_expand (hd : Strip.Valid M h) (hf : rapidWave f) (hg : rapidWave g) :
    axial_tri M h (f+g) (f+g) (f+g) = axial_tri M h f f f + 3*axial_tri M h g f f +
      (axial_tri M h g g g + 3*axial_tri M h f g g) := by
  have hu := add_rapid hf hg
  rw [axial_linear hd hu hu hf hg,axial_cycle M h (f+g) (f+g) f,axial_cycle M h (f+g) (f+g) g,
    axial_linear hd hu hf hf hg,axial_linear hd hu hg hf hg]
  rw [axial_cycle M h (f+g) f f,axial_cycle M h (f+g) f g,axial_cycle M h (f+g) g f,axial_cycle M h (f+g) g g,
    axial_linear hd hf hf hf hg,axial_linear hd hf hg hf hg,axial_linear hd hg hf hf hg,axial_linear hd hg hg hf hg,
    axial_cycle M h f f g,axial_cycle M h f g f,axial_cycle M h g g f,axial_cycle M h g f g]
  ring

lemma axial_real_bound (hd : Strip.Valid M h) (hf : rapidWave f) (hα : ‖α‖ ≤ 1)
    (h₁ : ‖axial_tri M h f f f‖ ≤ b) (h₂ : ‖axial_tri M h (star f) f f‖ ≤ b) :
    ‖bracket (Quartic.axial_forcing M h f α) (Quartic.realWave f α)‖ ≤ 8*b := by
  let a := α • f
  have ha := smul_rapid hf α
  have hw : rapidWave (Quartic.realWave f α) := add_rapid ha (star_rapid ha)
  have hw' : star (Quartic.realWave f α) = Quartic.realWave f α := by
    funext z x
    simp [Quartic.realWave,add_comm]
  have he : bracket (Quartic.realWave f α) (Quartic.axial_forcing M h f α) =
      axial_tri M h (a + star a) (a + star a) (a + star a) := by
    rw [show a + star a = Quartic.realWave f α from rfl,axial_tri,hw']
    congr 1
    funext z x
    simp only [Quartic.axial_forcing,axial_sourceW,Carrier.axial_mult,sq,Pi.mul_apply]
  have hu := star_rapid hf
  have h₃ : ‖axial_tri M h a a a‖ ≤ b := by
    rw [axial_scale_three hd hf hf hf,norm_mul,norm_mul,norm_mul]
    exact le_trans (by calc
      _ ≤ 1*(1*(1*‖axial_tri M h f f f‖)) := by gcongr
      _ = _ := by simp) h₁
  have h₄ : ‖axial_tri M h (star a) a a‖ ≤ b := by
    unfold a
    rw [star_smul,axial_scale_three hd hu hf hf,norm_mul,norm_mul,norm_mul,norm_star]
    exact le_trans (by calc
      _ ≤ 1*(1*(1*‖axial_tri M h (star f) f f‖)) := by gcongr
      _ = _ := by simp) h₂
  rw [← Quartic.bracket_conj hw (Quartic.axial_force_rapid hd hf α),Complex.norm_conj,he,
    axial_expand hd ha (star_rapid ha),axial_mirror,show axial_tri M h a (star a) (star a) =
      conj (axial_tri M h (star a) a a) by rw [← axial_mirror,star_star]]
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) (norm_add_le ..)).trans ?_)
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  rw [show ‖(3:ℂ)‖ = 3 by norm_num]
  linarith
end Corner.CubicDecay

-- Fibre-weighted version of Resonant.CubicDecay.Identity
namespace Corner.CubicDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}
open SupWave
variable {N : ι → ℕ} {Y : ι → Strip.Field} {P : Strip.Field}
  {X : ι → ℂ} {W : ι → Wave} {d : ℕ}

lemma axial_three (M : Cylinder) (h : ℝ) (n : ℕ) (f : Wave) :
    axial_tri M h (tone n f) (tone n f) (tone n f) = osc (3*n) f (Carrier.axial_mult M h (f*f)) := by
  unfold axial_tri osc bracket
  congr 1
  funext z x
  have he : phase ((↑(3*n:ℕ):ℝ)*x) = phase (n*x) * phase (n*x) * phase (n*x) := by
    rw [show (↑(3*n:ℕ):ℝ)*x = n*x + n*x + n*x by push_cast; ring,
      Orbit.phase_add,Orbit.phase_add]
  simp only [Pi.star_apply,star_star,Carrier.axial_mult,Pi.mul_apply,tone,he]
  ring

lemma axial_one (M : Cylinder) (h : ℝ) (n : ℕ) (f : Wave) :
    axial_tri M h (star (tone n f)) (tone n f) (tone n f) =
      osc n (star f) (Carrier.axial_mult M h (f*f)) := by
  unfold axial_tri osc bracket
  congr 1
  funext z x
  simp only [Pi.star_apply,star_star,Carrier.axial_mult,Pi.mul_apply,tone,star_mul]
  linear_combination (star (f z x) * (Corner.FibreMultiplier.value M h z x:ℂ) * phase (n*x) *
    f z x ^ 2) * Orbit.phase_cancel (n*x)

def AxialBound (M : Cylinder) (h : ℝ) (f : Wave) (C : ℝ) :=
  ∀ α : ℂ, ‖α‖ ≤ 1 → ‖bracket (Quartic.axial_forcing M h f α) (Quartic.realWave f α)‖ ≤ C
end Corner.CubicDecay
