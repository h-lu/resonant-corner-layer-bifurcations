module
public import Resonant.Lens.Fast
public import Resonant.Reference.InnerBounds

@[expose] public noncomputable section
namespace Corner.Lens
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Gauge OuterPath
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}
variable {b : ι → Probe M} {p₀ : Probe M} {f g u w : Piece N}


def centralBand (b : ι → Probe M) :=
  ∀ i, (b i).x ∈ band (b i).d

structure Focus (b : ι → Probe M) (L : ℝ) : Prop where
  band : centralBand b
  nonneg : 0 ≤ L
  resolves : Resolves b L 1 signed

lemma Focus.direct (hb : centralBand b) : Focus b 1 :=
  ⟨hb,zero_le_one,Resolves.direct _ _ le_rfl⟩

lemma Focus.signed (h : Focus b L) : Seen (fun i => (b i).spot) Sample.signed :=
  signed_seen h.band

lemma Focus.tube (h : Focus b L) (i : ι) : (b i).x ∈ region (b i).c.base.tube :=
  in_tube (b := fun i => (b i).spot) h.band i

def readout (W : Profile N) : Piece N :=
  fun a _ h x => W a x (a.tube.ρ x/h)

variable {W : Profile N} {n : ℤ}

lemma Focus.weighted (h : Focus b L) (hw : Whorl.Expressed M.P n W) :
    Weighted (fun i => br n ((b i).a.tube.ρ (b i).x / (b i).h))
      (fun _ : ι => (0:Box N)) (fun i => (b i).view L (readout W)) := by
  let T := fun i => along W (b i).c
  let Z := fun i => (b i).motion L
  let U := fun i => (b i).view L (fast Sample.signed 1)
  have hg : Growth (fun i => Z i 0) n T := by
    simp only [Z,Probe.motion_zero]
    exact expressed (b := fun i => (b i).spot) hw h.band
  have he : Extends (fun i => Z i 0) T := fun i =>
    ⟨univ ×ˢ region (b i).c.base.tube,isOpen_univ.prod (region_open _),
      by simp only [Z,Probe.motion_zero]; exact ⟨mem_univ _,h.tube i⟩,
      hw.joint _⟩
  have ht := hg.sample (F := Z) (y := fun _ => 0) (G := U) he (motion_tame b h.nonneg)
    (h.resolves.fast_tame h.nonneg h.signed (fun _ _ => rfl))
  refine (ht.change (v := fun i => br n ((b i).a.tube.ρ (b i).x / (b i).h)) ?_).congr ?_
  · intro i
    simp [U,fast,Sample.signed]
  intro i
  exact .of_forall fun z => by simp [U,T,Z,Probe.view,Probe.move,Probe.read,
    Sample.along,fast,Sample.signed,readout]

lemma Focus.bounded (h : Focus b L) (hw : Whorl.Expressed M.P 0 W) :
    Cost b L 0 (readout W) :=
  (h.weighted hw).change fun i => by simp [br]

lemma Focus.linear (h : Focus b L) (hw : Whorl.Expressed M.P 1 W) :
    Cost b L (-1) (readout W) := by
  have ht := h.weighted hw
  obtain ⟨C,hC,hc⟩ := h.signed.value
  refine ⟨fun i => (b i).pow _,ht.smooth,fun k => ?_⟩
  obtain ⟨D,hD,hd⟩ := ht.bound k
  refine ⟨D*(1+C),by positivity,fun i => (hd i).trans ?_⟩
  rw [mul_assoc,Real.rpow_neg ((b i).pos.le),Real.rpow_one,← div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hD.le
  have hh : |(b i).a.tube.ρ (b i).x| ≤ C := by
    rw [← Real.norm_eq_abs]; exact hc i
  rw [br,zpow_one,abs_div,abs_of_pos (b i).pos,le_div_iff₀ (b i).pos,
    add_mul,div_mul_cancel₀ _ (b i).pos.ne',one_mul]
  exact add_le_add (b i).small hh

end Corner.Lens
