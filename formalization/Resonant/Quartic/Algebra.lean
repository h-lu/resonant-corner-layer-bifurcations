module
public import Resonant.Quartic.Resolvent
public import Resonant.Packets.Mirror

@[expose] public noncomputable section
namespace Corner.Quartic
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}


lemma bracket_add (hf : rapidWave f) (hg : rapidWave g) (hu : rapidWave u) :
    bracket f (g+u) = bracket f g + bracket f u := by
  have hr := read (Meridian.mem hf)
  have ht := read (Meridian.mem hg)
  have hw := read (Meridian.mem hu)
  rw [hr.bracket_eq (ht.add hw),hr.bracket_eq ht,hr.bracket_eq hw,inner_add_right,add_div]

lemma bracket_sub (hf : rapidWave f) (hg : rapidWave g) (hu : rapidWave u) :
    bracket f (g-u) = bracket f g - bracket f u := by
  have hr := read (Meridian.mem hf)
  have ht := read (Meridian.mem hg)
  have hw := read (Meridian.mem hu)
  rw [hr.bracket_eq (ht.sub hw),hr.bracket_eq ht,hr.bracket_eq hw,inner_sub_right,sub_div]

lemma bracket_mul (hf : rapidWave f) (hg : rapidWave g) (s : ℂ) :
    bracket f (s • g) = s * bracket f g := by
  have hr := read (Meridian.mem hf)
  have ht := read (Meridian.mem hg)
  rw [hr.bracket_eq (ht.smul s),hr.bracket_eq ht,inner_smul_right,mul_div_assoc]

lemma bracket_zero (hf : rapidWave f) : bracket f 0 = 0 := by
  rw [(read (Meridian.mem hf)).bracket_eq Rep.zero,inner_zero_right,zero_div]

lemma form_add (D : Realization v M h m)
    (hf : rapidWave f) (hg : rapidWave g) (hu : rapidWave u) :
    cylinderForm v M h m f (g+u) = cylinderForm v M h m f g + cylinderForm v M h m f u := by
  have he : Meridian.lift D.scale (add_rapid hg hu) =
      Meridian.lift D.scale hg + Meridian.lift D.scale hu := by
    symm
    apply lift_ext
    rw [map_add,J_lift,J_lift]
    exact (read (Meridian.mem hg)).add (read (Meridian.mem hu))
  have hr := lifted D.scale hf
  unfold cylinderForm
  rw [D.form_eq hr (lifted _ (add_rapid hg hu)),D.form_eq hr (lifted _ hg),D.form_eq hr (lifted _ hu),
    he,map_add,inner_add_right,add_div]

lemma form_mul (D : Realization v M h m) (hf : rapidWave f) (hg : rapidWave g) (s : ℂ) :
    cylinderForm v M h m f (s • g) = s * cylinderForm v M h m f g := by
  have he : Meridian.lift D.scale (smul_rapid hg s) = s • Meridian.lift D.scale hg := by
    symm
    apply lift_ext
    rw [map_smul,J_lift]
    exact (read (Meridian.mem hg)).smul s
  have hr := lifted D.scale hf
  unfold cylinderForm
  rw [D.form_eq hr (lifted _ (smul_rapid hg s)),D.form_eq hr (lifted _ hg),
    he,map_smul,inner_scale_right,mul_div_assoc]

lemma form_sub (D : Realization v M h m)
    (hf : rapidWave f) (hg : rapidWave g) (hu : rapidWave u) :
    cylinderForm v M h m f (g-u) = cylinderForm v M h m f g - cylinderForm v M h m f u := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ u,form_add D hf hg (smul_rapid hu _),form_mul D hf hu]
  ring


end Corner.Quartic
