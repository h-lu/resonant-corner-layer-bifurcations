module
public import Resonant.Azimuthal.Finite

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

def Thin (h : ℝ) (φ : Slot → ℝ) :=
  ∀ p : Slot, Rlog h / 2 < |p.1| → φ p = 0

def output (S : Meridian.Scale) (M : Cylinder) (h b : ℝ) (φ : Slot → ℝ) : Slot → ℝ :=
  fun p => (full S M h b (OrthogonalTube.cast φ) p).re

lemma full_off (hd : Strip.Valid M h) (ht : Thin h φ)
    (S : Meridian.Scale) (b : ℝ) (hp : Rlog h / 2 < |p.1|) :
    full S M h b (OrthogonalTube.cast φ) p = 0 := by
  have he : Agrees (pairOf p) (slice (OrthogonalTube.cast φ) p.2.2) 0 := by
    filter_upwards [continuous_fst.abs.continuousAt.eventually (lt_mem_nhds hp)] with q hq
    simp only [slice,OrthogonalTube.cast,ht (q.1,q.2,p.2.2) hq,Complex.ofReal_zero,Pi.zero_apply]
  have ha : (fun t => OrthogonalTube.cast φ (p.1,p.2.1,t)) = fun _ => (0:ℂ) :=
    funext fun t => by simp only [OrthogonalTube.cast,ht (p.1,p.2.1,t) hp,Complex.ofReal_zero]
  have hu := he.main_eq S M h
  rw [zero_main hd] at hu
  simp only [pairOf,Pi.zero_apply] at hu
  rw [full,angle,hu,ha,OrthogonalTube.cast,ht p hp]
  simp

lemma full_per (hd : Strip.Valid M h) (hf : Waveform M h φ)
    (S : Meridian.Scale) (b z : ℝ) :
    Repeat (fun q => full S M h b (OrthogonalTube.cast φ) (z,q)) := by
  have hx (x t : ℝ) : (OrthogonalTube.cast φ) (z,x+period,t) = (OrthogonalTube.cast φ) (z,x,t) := congrArg Complex.ofReal ((hf.per z).1 t x)
  constructor
  · intro t x
    have hp := (main_rapid hd S (rapid_slice hf t)).2.1 z x
    simp only [full,angle,hp,hx]
  · intro x t
    have he : slice (OrthogonalTube.cast φ) (t+period) = slice (OrthogonalTube.cast φ) t :=
      funext fun u => funext fun v => per_cast hf u v t
    have ha := Strip.deriv_periodic (Strip.deriv_periodic (per_cast hf z x)) t
    simp only [full,angle,he,ha,per_cast hf z x t]

lemma full_dummy (hf : Waveform M h φ) (ht : M.toroidal = false)
    (S : Meridian.Scale) (b z x t : ℝ) :
    full S M h b (OrthogonalTube.cast φ) (z,x,t) = full S M h b (OrthogonalTube.cast φ) (z,x,0) := by
  have he : slice (OrthogonalTube.cast φ) t = slice (OrthogonalTube.cast φ) 0 :=
    funext fun u => funext fun v => congrArg Complex.ofReal (hf.dummy ht u v t)
  have ha : (fun s => OrthogonalTube.cast φ (z,x,s)) = fun _ => (φ (z,x,0) : ℂ) :=
    funext fun s => congrArg Complex.ofReal (hf.dummy ht z x s)
  simp only [full,angle,he,ha]
  simp [OrthogonalTube.cast,hf.dummy ht z x t]

lemma output_wave (hd : Strip.Valid M h) (hf : Waveform M h φ) (ht : Thin h φ)
    (S : Meridian.Scale) (b : ℝ) : Waveform M h (output S M h b φ) := by
  refine ⟨Complex.reCLM.contDiff.comp (full_smooth hd (smooth_cast hf) S b),fun z => ?_,?_,?_⟩
  · have he := full_per hd hf S b z
    exact ⟨fun x => (he.1 x).comp Complex.re,fun x => (he.2 x).comp Complex.re⟩
  · exact fun hm z x t => congrArg Complex.re (full_dummy hf hm S b z x t)
  · intro p hp
    rw [output,full_off hd ht S b ((half_lt_self hd.log).trans_le hp),Complex.zero_re]

end Corner.Azimuthal
