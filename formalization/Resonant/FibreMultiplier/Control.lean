module
public import Resonant.FibreMultiplier.Product
public import Resonant.PacketBounds.Bounded
public import Resonant.PacketBounds.Multiplier
public import Resonant.PacketBounds.Square
public import Resonant.PacketBounds.Inverse

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.PacketBounds.Bounded
namespace Corner.PacketBounds
open Set Filter Topology MeasureTheory Meridian Away ModelTail
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s c C : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : Corner.E k}
  {S : Scale} {P : Packets.System v M h} {j : Fin r} {m : ℤ}
  {f g : Wave} {ι κ : Type} {R : Regime ι} {T : Regime κ} {σ : κ → ι}
  {U W Y : ι → Packet r} {B K : ι → ℝ} {F G : ι → Wave}
open Packets

lemma Bounded.axial_square (hu : Bounded h C u) (hh : 0 ≤ h) (M : Fin r → Cylinder) :
    Bounded h (C+C) (axial_packetSquare M h u) := by
  intro j m hm
  have he : convolution (u j) m = 0 := by
    refine convolution_zero fun d => ?_
    by_cases hd : C < h * (d.natAbs : ℝ)
    · exact Or.inl (hu j d hd)
    refine Or.inr (hu j _ ?_)
    have hi : (m.natAbs:ℝ) ≤ (d.natAbs:ℝ) + ((m-d).natAbs:ℝ) := by
      exact_mod_cast (show m.natAbs ≤ d.natAbs + (m-d).natAbs by omega)
    linarith only [hm,hd,mul_le_mul_of_nonneg_left hi hh]
  change Strip.asWave (fun p => FibreMultiplier.value (M j) h p.1 p.2) * convolution (u j) m = 0
  rw [he,mul_zero]
end Corner.PacketBounds

-- Fibre-weighted version of Resonant.PacketBounds.Multiplier
namespace Corner.PacketBounds
open Set Filter Topology MeasureTheory Meridian Away ModelTail
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s c C : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : Corner.E k}
  {S : Scale} {P : Packets.System v M h} {j : Fin r} {m : ℤ}
  {f g : Wave} {ι κ : Type} {R : Regime ι} {T : Regime κ} {σ : κ → ι}
  {U W Y : ι → Packet r} {B K : ι → ℝ} {F G : ι → Wave}
open Packets
open RankOne
open GraphBounds
variable {Λ : ι → ℝ} {E₀ : ι → Fin k → Packet r} {X : ι → Corner.E k}
variable {D : Cylinder} {V : Strip.Field} {p : Strip.Plane}

def axial_background (D : Cylinder) (p : Strip.Plane) := FibreMultiplier.leading D p.2

def axial_variation (D : Cylinder) (h : ℝ) (p : Strip.Plane) :=
  FibreMultiplier.coeff D (Strip.radius D h p) p.2 * ((Strip.valB D h p)^2 / Strip.valU D h p) - FibreMultiplier.leading D p.2

lemma axial_background_symbol (hm : ModelSmooth D) (R : Regime ι) :
    GraphBounds.Symbol R (fun _ => axial_background D) := by
  obtain ⟨h,hd⟩ := (Strip.valid hm).exists
  have hs : ContDiff ℝ ∞ (axial_background D) := hd.axial_nzero_smooth.comp contDiff_snd
  refine ⟨Eventually.of_forall fun _ => ⟨hs,fun _ hf => hd.axial_nzero_mul hf⟩,fun d => ?_⟩
  obtain ⟨C,hC,hb⟩ := angular_bound hs (fun _ => hd.axial_nzero_per)
    (fun z => funext fun p => by simp [axial_background]) d
  exact ⟨_,Variation.Growth.const hC,Eventually.of_forall fun _ => hb⟩

lemma axial_variation_symbol (hm : ModelSmooth D) (R : Regime ι) :
    GraphBounds.Symbol R (fun i => Strip.mask D (R.h i) (axial_variation D (R.h i))) := by
  have hf := Strip.frame hm
  have hs : TubeJets.Controlled R (fun i p =>
      FibreMultiplier.coeff D (Strip.radius D (R.h i) p) p.2 * ((Strip.valB D (R.h i) p)^2 / Strip.valU D (R.h i) p)) := by
    have he (h : ℝ) (p : Strip.Plane) :
        Band.axial_src D (Band.rescale h p) = FibreMultiplier.coeff D (Strip.radius D h p) p.2 * ((Strip.valB D h p)^2 / Strip.valU D h p) := by
      rw [Band.axial_src,TubeJets.val_b_point]
      change FibreMultiplier.coeff D (h * p.1 * D.a p.2) p.2 *
        (_ / D.U (h * p.1 * D.a p.2) p.2) = _
      rw [mul_right_comm h p.1]
      rfl
    simpa only [he] using TubeJets.smooth (Band.axial_src_smooth hf) R
  obtain ⟨h,hd⟩ := (Strip.valid hm).exists
  have hb : Band.Smooth (axial_background D) :=
    ⟨fun _ => hd.axial_nzero_per,Eventually.of_forall fun _ _ =>
      (hd.axial_nzero_smooth.comp contDiff_snd).contDiffAt⟩
  refine TubeJets.symbol ((TubeJets.cutoff hf R).mul (hs.sub (TubeJets.smooth hb R))) ?_
  filter_upwards [R.down.eventually (Strip.valid hm)] with i hi
  exact (((FibreMultiplier.inside hi.toFrame _).mul
    ((hi.vb.pow 2).div hi.vu (fun _ hp => (hi.valU_pos hp).ne'))).sub hi.axial_nzero_in).masked hi

lemma axial_multiplied (hm : ModelSmooth D) (hf : Local R F) :
    Local R (fun i z x => (FibreMultiplier.value D (R.h i) z x:ℂ) * F i z x) := by
  refine ((hf.symbol (axial_background_symbol hm R)).add (hf.symbol (axial_variation_symbol hm R))).congr ?_
  filter_upwards with i
  funext z x
  simp only [FibreMultiplier.value,Strip.asWave,Strip.mask,axial_background,axial_variation,Strip.valB,Strip.valU,
    Strip.radius,Pi.add_apply,Pi.mul_apply]
  push_cast
  ring
end Corner.PacketBounds

-- Fibre-weighted version of Resonant.PacketBounds.Square
namespace Corner.PacketBounds
open Set Filter Topology MeasureTheory Meridian Away ModelTail
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s c C : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : Corner.E k}
  {S : Scale} {P : Packets.System v M h} {j : Fin r} {m : ℤ}
  {f g : Wave} {ι κ : Type} {R : Regime ι} {T : Regime κ} {σ : κ → ι}
  {U W Y : ι → Packet r} {B K : ι → ℝ} {F G : ι → Wave}
open Packets
open RankOne
open GraphBounds
variable {Λ : ι → ℝ} {E₀ : ι → Fin k → Packet r} {X : ι → Corner.E k}
variable {D : Cylinder} {V : Strip.Field} {p : Strip.Plane}

theorem Control.axial_square (H : Control v M S) (hu : Tame R M U) :
    Tame R M (fun i => axial_packetSquare M (R.h i) (U i)) := by
  obtain ⟨C,hC,hb⟩ := hu.bound
  refine ⟨?_,⟨C+C,add_nonneg hC hC,?_⟩,fun j => axial_multiplied (H.models j) (hu.convolve j)⟩
  · filter_upwards [hu.real,H.ranges R] with i hi hd
    exact axial_square_real (fun j => (hd j).valid) hi
  filter_upwards [hb,R.pos] with i hi hp
  exact hi.axial_square hp.le M
end Corner.PacketBounds

-- Fibre-weighted version of Resonant.PacketBounds.Inverse
namespace Corner.PacketBounds
open Set Filter Topology MeasureTheory Meridian Away ModelTail
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s c C : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : Corner.E k}
  {S : Scale} {P : Packets.System v M h} {j : Fin r} {m : ℤ}
  {f g : Wave} {ι κ : Type} {R : Regime ι} {T : Regime κ} {σ : κ → ι}
  {U W Y : ι → Packet r} {B K : ι → ℝ} {F G : ι → Wave}
open Packets
open RankOne
open GraphBounds
variable {Λ : ι → ℝ} {E₀ : ι → Fin k → Packet r} {X : ι → Corner.E k}
variable {D : Cylinder} {V : Strip.Field} {p : Strip.Plane}
variable {I : ι → Set ℝ} {d : Fin k → Packet r} {J : ι → Fin k → Packet r}

def axial_source (M : Fin r → Cylinder) (h : ℝ) (e : Fin k → Packet r) (x : Corner.E k) :=
  axial_packetSquare M h (packetSum e x)

lemma axial_inverse_mass (P : Packets.System v M h) (hh : 0 < h) (hf : MFrame v M h A e)
    (hg : Gap v M h t A) (hu : AxialModelInverseSquare v M h e x u) :
    ‖packetPair u u‖ ≤ (h^t)⁻¹ * (h^t)⁻¹ *
      ‖packetPair (axial_source M h e x) (axial_source M h e x)‖ := by
  have ht := Real.rpow_pos_of_pos hh t
  have hw : RealPacket M (axial_source M h e x) := axial_square_real P.valid (Packets.combination hf.2.1 x)
  have he := PacketGap.inverse_bound P hf hu.1 hw hu.2.1 hu.2.2 ht.le hg
  rw [Real.norm_of_nonneg (PacketGap.positive_mass P.S hu.1),← mul_inv,
    ← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm,← sq]
  exact he.trans (Real.le_norm_self _)

theorem Control.axial_inverse (H : Control v M S)
    (hf : ∀ᶠ i in R.l, MFrame v M (R.h i) (I i) (E₀ i))
    (hg : ∀ᶠ i in R.l, Gap v M (R.h i) t (I i))
    (he : ∀ j, Tame R M (fun i => E₀ i j)) (hx : ∀ j, Cost R false (fun i => X i j)) :
    let F := fun i => axial_source M (R.h i) (E₀ i) (X i)
    Tame R M F ∧ ∃ U : ι → Packet r, Tame R M U ∧
      ∀ᶠ i in R.l, AxialModelInverseSquare v M (R.h i) (E₀ i) (X i) (U i) ∧
        PacketGap.Residual v M (R.h i) 0 (U i) (Packets.project (E₀ i) (F i)) := by
  intro F
  have hw : Tame R M F := H.axial_square (Tame.combine he hx)
  have hh : ∀ᶠ i in R.l, ∃ u, ∃ _ : Unit,
      AxialModelInverseSquare v M (R.h i) (E₀ i) (X i) u := by
    filter_upwards [hf,hg,H.systems R,R.pos] with i hi hj ⟨P⟩ hp
    have hz : CoversNull v M (R.h i) (I i) := fun w h =>
      hj _ w h (by rw [abs_zero]; exact (Real.rpow_pos_of_pos hp t).le)
    obtain ⟨u,hu,_⟩ := P.axial_inverse hi hz (X i)
    exact ⟨u,(),hu⟩
  obtain ⟨U,_,hu⟩ := ReverseTransfer.select₂ hh
  have hr : ∀ᶠ i in R.l, PacketGap.Residual v M (R.h i) 0 (U i) (Packets.project (E₀ i) (F i)) := by
    filter_upwards [hf,hu,H.systems R,hw.real] with i hi hj ⟨P⟩ hk
    exact PacketGap.projected_rhs P hi hj.1 hk hj.2.1 hj.2.2
  refine ⟨hw,U,H.residual (B := fun _ => 0) (hu.mono fun _ hi => hi.1)
    (Tame.project he hw S) hr (a := 0) le_rfl (Eventually.of_forall fun _ => by simp) ?_,hu.and hr⟩
  have hi := RankOne.inv_power R t
  apply Cost.of_le (R := R) (b := false) (A := fun i =>
    (R.h i ^ t)⁻¹ * (R.h i ^ t)⁻¹ * ‖packetPair (F i) (F i)‖) ?_ ?_
  · have hb : Growth R (fun i => ‖(R.h i ^ t)⁻¹ * (R.h i ^ t)⁻¹‖) := hi.mul hi
    have hm : Growth R (fun i => ‖packetPair (F i) (F i)‖) := hw.mass
    apply grow_le (hb.mul hm R.scale)
    · exact R.pos.mono fun i hp => by positivity
    exact Eventually.of_forall fun _ => mul_le_mul_of_nonneg_right (Real.le_norm_self _)
      (norm_nonneg _)
  filter_upwards [hf,hg,H.systems R,R.pos,hu] with i hi hj ⟨P⟩ hp hk
  exact axial_inverse_mass P hp hi hj hk
end Corner.PacketBounds
