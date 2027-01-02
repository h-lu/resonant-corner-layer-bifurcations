module
public import Resonant.Whorl.Products

@[expose] public noncomputable section
namespace Corner.Whorl
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore NormalODE Sample
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k l : ℕ} {m n : ℤ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {P : Pool N} {a b : Site N} {c : Sample.Path N} {z : ℝ × E N}
    {F : Slow N X} {G : Slow N Y} {A B : Slow N ℝ}
    {O : Set X} {U : Set Y} {W H : Profile N} {v : Normal}


namespace Expressed

lemma derivative [FiniteDimensional ℝ X] {V : X → Line}
    (ho : IsOpen O) (hp : Parameter P O F) (hv : Both O m V)
    (he : ∀ a, EqOn (W a) (V ∘ F a) (region a.tube)) (u : E N) :
    Expressed P m (fun a => pd (W a) u) := by
  let b := Module.finBasis ℝ X
  let c := fun i a x => b.repr (fderiv ℝ (F a) x u) i
  have hc (i) : Amplitude P (c i) :=
    (hp.toAmplitude.dir u).post (b.coord i).toContinuousLinearMap.contDiff
  let B := fun i a => pd V (b i) ∘ F a
  have hb (i) : Expressed P m (B i) := ⟨ho,hp,hv.dir ho (b i),fun _ _ _ => rfl⟩
  refine (total (I := Finset.univ)
    (U := fun i a => coeff (c i a) * B i a) fun i _ => (hb i).by_coeff (hc i)).congr ?_
  intro a x hx
  ext s
  have h0 : (fun y => W a y s) =ᶠ[𝓝 x] (fun y => V y s) ∘ F a :=
    ((he a).eventuallyEq_of_mem ((region_open _).mem_nhds hx)).mono fun _ ht => congrFun ht s
  rw [pd,h0.fderiv_eq,fderiv_comp x
    ((hv.reg.at_s (hp.maps a hx) s).differentiableAt (by simp))
    ((hp.smooth a x hx).differentiableAt (by simp)),ContinuousLinearMap.comp_apply]
  conv_lhs => arg 2; rw [← b.sum_repr (fderiv ℝ (F a) x u)]
  simp only [map_sum,map_smul,Finset.sum_apply]
  rfl

lemma dir (h : Expressed P m W) (u : E N) :
    Expressed P m (fun a => pd (W a) u) := by
  obtain ⟨ho,hp,hv,he⟩ := h
  exact derivative ho hp hv he u

lemma slow (h : Expressed P m W) : Expressed P m (fun a => RefBuild.slow (W a)) :=
  total (I := Finset.univ)
    (U := fun i a => pd (pd (W a) (RefBuild.axis i)) (RefBuild.axis i)) fun i _ =>
      (h.dir (RefBuild.axis i)).dir (RefBuild.axis i)

lemma mixed (h : Expressed P m W) :
    Expressed P (m-1) (fun a => RefBuild.mixed a.tube.ρ (W a)) := by
  have hl : Expressed P (m-1) (fun a => rd (W a) 1) := by
    simpa only [Nat.cast_one] using h.line 1
  unfold RefBuild.mixed
  refine total (P := P) (I := Finset.univ) (U := fun i a =>
    coeff (df (df a.tube.ρ (RefBuild.axis i)) (RefBuild.axis i)) * rd (W a) 1 +
      coeff (fun x => 2 * df a.tube.ρ (RefBuild.axis i) x) * pd (rd (W a) 1) (RefBuild.axis i)) ?_
  intro i _
  have hc := (amplitude_signed P).dir (RefBuild.axis i)
  exact (hl.by_coeff (hc.dir (RefBuild.axis i))).plus
    ((hl.dir (RefBuild.axis i)).by_coeff ((Amplitude.const P (2:ℝ)).mul hc))

end Expressed



namespace Expressed

lemma agree (h : Expressed P m W) (he : Twin a.d b.d y) (s : ℝ) :
    Identical y (fun x => W a x s) (fun x => W b x s) := by
  obtain ⟨ho,hp,hv,hw⟩ := h
  have ha : y ∈ region a.tube := (a.tube.near a.valid he.fst).self_of_nhds
  have hb : y ∈ region b.tube := (b.tube.near b.valid he.snd).self_of_nhds
  have hh := (hp.agree he).post (hv.reg.at_s (hp.maps b hb) s)
  exact fun k => (hh k).change (.of_forall fun _ =>
    ((hw a).eventuallyEq_of_mem ((region_open _).mem_nhds ha)).mono fun _ h => congrFun h s)
    (((hw b).eventuallyEq_of_mem ((region_open _).mem_nhds hb)).mono fun _ h => congrFun h s)

lemma joint (h : Expressed P m W) (c : Sample.Path N) :
    Reg (univ ×ˢ region c.base.tube) (along W c) := by
  obtain ⟨ho,hp,hv,hw⟩ := h
  refine Reg.congr (pull_reg hv.reg (A := along _ c)
    (O := univ ×ˢ region c.base.tube) (fun z hz => hp.joint c z hz.2)
    (fun z hz => hp.maps (c.run z.1) hz.2)) (isOpen_univ.prod (region_open _)) ?_
  exact fun z hz => hw _ hz.2

end Expressed


end Corner.Whorl
