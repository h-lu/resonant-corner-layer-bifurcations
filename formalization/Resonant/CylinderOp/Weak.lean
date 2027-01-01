module
public import Resonant.CylinderOp.Flux

@[expose] public noncomputable section
namespace Corner.CylinderOp
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F G : Line} {a b C h z x t k : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {p q : Plane} {I J : Axis}
open Words
variable {d e : Letter} {s r : List Letter} {P Q : Strip.Field}
variable {y y' : H} {c : ℝ} {T U : Words.Pairing}
open Away
variable {ι : Type} {R : Regime ι} {A D : ι → Words.Pairing}
  {B K : ι → ℝ} {Y W : ι → Wave} {χ : ι → ℂ} {E : ι → Strip.Field}
variable {H₁ H₂ : ι → Wave → ℂ}
variable {D₀ : Cylinder} {ρ σ : ℝ} {V : Matrix} {u₀ w₀ : Triple}


lemma by_flux (hd : Valid M h) (hs : S.L.potential = v.lower)
    (hg : rapidWave g) (hf : rapidWave f) (m : ℕ) :
    cylinderForm v M h m g f =
      bracket g (flux S M h 0 f) + bracket (dz g) (flux S M h 1 f) +
      bracket (dx g) (flux S M h 2 f) + (((h*m)^2:ℝ):ℂ) * bracket g f := by
  have ht := lifted S hg
  have hu := lifted S hf
  have hr (I : Axis) := read (Meridian.mem (flux_rapid hd S I hf))
  have ha := ((((Integrates.factor ht.val (hr 0)).add (Integrates.factor ht.z (hr 1))).add
    (Integrates.factor ht.x (hr 2))).add ((Integrates.factor ht.val hu.val).mul (((h*m)^2:ℝ):ℂ)))
  have he := ha.congr (ψ := Function.uncurry (raw v M h m (waveJet g) (waveJet f))) (by
    intro p
    rw [Function.uncurry_apply_pair,hd.raw_eq hs,blended,← polar_add,by_rows,
      read_flux,read_flux,read_flux]
    rfl)
  have hi := (Integrates.original hd hs m ht hu).eq.symm.trans he.eq
  apply mul_left_cancel₀ period_ne
  rw [cylinderForm,hd.form hs m ht hu,hi,ht.val.scalar (hr 0),ht.z.scalar (hr 1),
    ht.x.scalar (hr 2),ht.val.scalar hu.val]
  simp only [waveJet]
  ring

lemma form (hd : Valid M h) (hs : S.L.potential = v.lower)
    (hg : rapidWave g) (hf : rapidWave f) (m : ℕ) :
    cylinderForm v M h m g f = bracket g (main S M h f) +
      (((h*m)^2:ℝ):ℂ) * bracket g f := by
  have hz := flux_rapid hd S 1 hf
  have hx := flux_rapid hd S 2 hf
  have ht := flux_rapid hd S 0 hf
  rw [by_flux hd hs hg hf,main,Quartic.bracket_sub hg (sub_rapid ht (dz_rapid hz)) (dx_rapid hx),
    Quartic.bracket_sub hg ht (dz_rapid hz)]
  linear_combination parts_z hg hz + parts_x hg hx

lemma equation (hd : Valid M h) (hs : S.L.potential = v.lower)
    (hg : rapidWave g) (hf : rapidWave f) (a : ℝ) :
    GraphBounds.discrepancy v M h a g f = bracket g (shifted S M h a f) := by
  rw [GraphBounds.discrepancy,form hd hs hg hf,shifted,Quartic.bracket_sub hg
    (main_rapid hd S hf) (smul_rapid hf _),Quartic.bracket_mul hg hf]
  simp

lemma strong (hd : Valid M h) (hs : S.L.potential = v.lower)
    (he : ModelTail.Solves v M h a f u) : shifted S M h a f = u := by
  have hf := shifted_rapid hd S a he.1
  have hh := sub_rapid hf he.2.1
  have ht := he.2.2 _ hh
  rw [equation hd hs hh he.1] at ht
  apply sub_eq_zero.mp
  apply Quartic.norm_zero hh
  rw [waveNorm,Quartic.bracket_sub hh hf he.2.1,ht,sub_self,Complex.zero_re,Real.sqrt_zero]

lemma tested (hd : Valid M h) (hs : S.L.potential = v.lower)
    (hg : rapidWave g) (hf : rapidWave f) (m : ℤ) (a : ℝ) :
    cylinderForm v M h m.natAbs g f - (a:ℂ)*bracket g f =
      bracket g (shifted S M h (PacketBounds.offset h a m) f) := by
  rw [← equation hd hs hg hf,GraphBounds.discrepancy,form hd hs hg hf,form hd hs hg hf,
    PacketBounds.offset]
  push_cast
  ring

end Corner.CylinderOp
