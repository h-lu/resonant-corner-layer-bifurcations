module
public import Resonant.Azimuthal.Full

@[expose] public noncomputable section
namespace Corner.Azimuthal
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

def series (φ : Slot → ℝ) := read (OrthogonalTube.cast φ)

lemma smooth_cast (hf : Waveform M h φ) :
    ContDiff ℝ ∞ (OrthogonalTube.cast φ) := Complex.ofRealCLM.contDiff.comp hf.smooth

lemma per_cast (hf : Waveform M h φ) (z x : ℝ) :
    Function.Periodic (fun t => OrthogonalTube.cast φ (z,x,t)) period :=
  fun t => congrArg Complex.ofReal ((hf.per z).2 x t)

lemma rapid_slice (hf : Waveform M h φ) (t : ℝ) :
    rapidWave (slice (OrthogonalTube.cast φ) t) := by
  have hd : Strip.Slab h (fun p => φ (p.1,p.2,t)) := by
    refine ⟨hf.smooth.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)),
      fun z => (hf.per z).1 t,fun p hp => hf.off _ ?_⟩
    change ¬ |p.1| ≤ 2 * Rlog h at hp
    change Rlog h ≤ |p.1|
    linarith [abs_nonneg p.1]
  exact hd.rapid

lemma read_off (hf : Waveform M h φ) (m : ℤ) (hz : Rlog h ≤ |z|) (x : ℝ) :
    series φ m z x = 0 := by
  have he (t : ℝ) : φ (z,x,t) = 0 := hf.off _ hz
  simp [series,read,coeff,OrthogonalTube.cast,he]

lemma read_per (hf : Waveform M h φ) (m : ℤ) (z : ℝ) :
    Function.Periodic (series φ m z) period := by
  intro x
  exact congrArg (coeff m) (funext fun t => congrArg Complex.ofReal ((hf.per z).1 t x))

lemma smooth_series (hf : Waveform M h φ) (m : ℤ) :
    ContDiff ℝ ∞ (Function.uncurry (series φ m)) := smooth_read (smooth_cast hf) m

lemma rapid (hf : Waveform M h φ) (m : ℤ) : rapidWave (series φ m) := by
  have hw (L : ℂ →L[ℝ] ℝ) : Strip.Slab h (L ∘ Function.uncurry (series φ m)) := by
    refine ⟨L.contDiff.comp (smooth_series hf m),fun z x => congrArg L (read_per hf m z x),?_⟩
    intro p hp
    change ¬ |p.1| ≤ 2 * Rlog h at hp
    have he : Rlog h ≤ |p.1| := by linarith [abs_nonneg p.1]
    rw [Function.comp_apply,Function.uncurry_apply_pair,read_off hf m he,map_zero]
  have hr := add_rapid (hw Complex.reCLM).rapid (smul_rapid (hw Complex.imCLM).rapid Complex.I)
  convert hr using 1
  funext z x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Strip.asWave,Function.comp_apply,
    Function.uncurry_apply_pair,Complex.reCLM_apply,Complex.imCLM_apply]
  rw [mul_comm,Complex.re_add_im]

lemma mirror (φ : Slot → ℝ) (m : ℤ) :
    series φ (-m) = conjugateWave (series φ m) := by
  funext z x
  exact neg m _ (fun t => by simp [OrthogonalTube.cast])

lemma dummy (hf : Waveform M h φ) (ht : M.toroidal = false) (hm : m ≠ 0) :
    series φ m = 0 := by
  funext z x
  have he : (fun t => OrthogonalTube.cast φ (z,x,t)) = fun _ => (φ (z,x,0) : ℂ) :=
    funext fun t => congrArg Complex.ofReal (hf.dummy ht z x t)
  rw [series,read,he,const hm]
  rfl

end Corner.Azimuthal
