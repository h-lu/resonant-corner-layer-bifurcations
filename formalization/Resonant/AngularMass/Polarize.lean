module
public import Resonant.AngularMass.Parseval

@[expose] public noncomputable section
namespace Corner.AngularMass
open Set Filter Topology MeasureTheory Meridian JetPull CylinderOp
open scoped Classical ContDiff InnerProductSpace ComplexConjugate NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {M : Cylinder} {S : Meridian.Scale} {h b z x t : ℝ} {m n : ℤ} {a d : ℂ}
  {F G : CylinderOp.Space} {f g : ℝ → ℂ} {u v : Wave} {p : Slot} {J : Finset ℤ}
  {l : ℕ} {𝓜 : Fin l → Cylinder} {φ ψ : Slot → ℝ} {V W : Fin l → Slot → ℝ}
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A : X × ℝ → ℂ} {q : X}
open PacketLift
variable {ν : Normal} {j : Fin l}
open Azimuthal
open PacketMass (μ Total point)
variable {r : ℝ} {d₁ d₂ : ℝ × ℝ} {k : ℕ}

lemma minus (hf : Waveform M h φ) (hg : Waveform M h ψ) : Waveform M h (φ-ψ) := by
  refine ⟨hf.smooth.sub hg.smooth,fun z =>
    ⟨fun t => ((hf.per z).1 t).sub ((hg.per z).1 t),
      fun x => ((hf.per z).2 x).sub ((hg.per z).2 x)⟩,?_,?_⟩
  · exact fun ht z x t => congrArg₂ (· - ·) (hf.dummy ht z x t) (hg.dummy ht z x t)
  · intro p hp
    rw [Pi.sub_apply,hf.off p hp,hg.off p hp,sub_self]

lemma series_sub (hf : Waveform M h φ) (hg : Waveform M h ψ) (m : ℤ) :
    series (φ - ψ) m = series φ m - series ψ m := by
  funext z x
  simp only [series,Azimuthal.read,OrthogonalTube.cast,Pi.sub_apply,Complex.ofReal_sub]
  exact Azimuthal.sub (line (smooth_cast hf) z x).continuous
    (line (smooth_cast hg) z x).continuous m

lemma cross (hu : rapidWave u) (hv : rapidWave v) :
    ((bracket u u).re + (bracket v v).re - (bracket (u-v) (u-v)).re) * (1/2) = (bracket u v).re := by
  have hu' := Meridian.read (Meridian.mem hu)
  have hv' := Meridian.read (Meridian.mem hv)
  have hs := hu'.sub hv'
  rw [hu'.bracket_eq hu',hv'.bracket_eq hv',hs.bracket_eq hs,hu'.bracket_eq hv',
    inner_sub_right,inner_sub_left,inner_sub_left]
  have he := inner_conj_symm (𝕜 := ℂ) (rep u) (rep v)
  simp only [div_eq_mul_inv,Complex.mul_re,← Complex.ofReal_inv,Complex.ofReal_im,mul_zero,
    Complex.sub_re,sub_zero,Complex.ofReal_re]
  have hh := congrArg Complex.re he
  simp only [Complex.conj_re] at hh
  rw [hh]
  ring

lemma polar (hf : Waveform M h φ) (hg : Waveform M h ψ) :
    (ChartMeasure.mean (φ * φ) + ChartMeasure.mean (ψ * ψ) -
      ChartMeasure.mean ((φ - ψ) * (φ - ψ))) * (1/2) = ChartMeasure.mean (φ * ψ) := by
  have hs := minus hf hg
  rw [PacketMass.mean_eq (prod_int hf hf),PacketMass.mean_eq (prod_int hg hg),
    PacketMass.mean_eq (prod_int hs hs),PacketMass.mean_eq (prod_int hf hg),
    show (1:ℝ)/2 = 2⁻¹ by ring]
  have hu := prod_int hf hf
  have hv := prod_int hg hg
  have ht := prod_int hs hs
  rw [← add_div,← sub_div,div_mul_eq_mul_div]
  refine congrArg (· / period^2) ?_
  simp only [← Function.comp_def]
  rw [← integral_add hu hv]
  erw [← integral_sub (hu.add hv) ht,← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun p => by
    simp only [Pi.add_apply,Function.comp_apply,Pi.mul_apply,Pi.sub_apply]
    ring)

theorem pairing (hf : Waveform M h φ) (hg : Waveform M h ψ) :
    HasSum (fun m => (bracket (series φ m) (series ψ m)).re) (ChartMeasure.mean (φ * ψ)) := by
  have he := (((parseval hf).add (parseval hg)).sub (parseval (minus hf hg))).mul_right (1/2)
  simp only [series_sub hf hg,cross (rapid hf _) (rapid hg _),polar hf hg] at he
  exact he

end Corner.AngularMass
