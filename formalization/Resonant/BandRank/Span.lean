module
public import Resonant.PacketSpace.Coefficient

@[expose] public noncomputable section
namespace Corner.BandRank
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open Module
variable {r k n j m i p : ℕ} {v : Normal} {M : Fin r → Cylinder} {Y : Cylinder}
  {L : Levels} {ψ : Traveling} {h a b c t ε K J T S δ : ℝ} {A : Set ℝ}
  {e : Fin k → Packet r} {u w y z : Packet r} {x : E k} {f g : Wave}
  {P : Packets.System v M h} {l : Fin r} {d : ℤ} {μ : ℂ}

lemma representatives {I : Type} (q : I → Meridian.H) (e : I → Wave)
    (hr : ∀ i, Rep (Meridian.unit • q i) (e i)) (hf : rapidWave f)
    (hs : rep f ∈ Submodule.span ℂ (range q))
    (he : ∀ i, rapidWave (e i)) : f ∈ Submodule.span ℂ (range e) := by
  let S := Submodule.span ℂ (range e)
  have H : ∀ y ∈ Submodule.span ℂ (range q), ∃ g ∈ S, rapidWave g ∧ Rep y g := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      refine ⟨Meridian.unit⁻¹ • e i, S.smul_mem _ (Submodule.subset_span (mem_range_self i)),
        smul_rapid (he i) _,?_⟩
      simpa only [inv_smul_smul₀ Meridian.unit_ne] using (hr i).smul Meridian.unit⁻¹
    | zero => exact ⟨0,S.zero_mem,zero_rapid,Rep.zero⟩
    | add a b _ _ ha hb =>
      obtain ⟨g,hg,hg',ht⟩ := ha
      obtain ⟨u,hu,hu',hs⟩ := hb
      exact ⟨_,S.add_mem hg hu,add_rapid hg' hu',ht.add hs⟩
    | smul c a _ ha =>
      obtain ⟨g,hg,hg',ht⟩ := ha
      exact ⟨_,S.smul_mem c hg,smul_rapid hg' _,ht.smul c⟩
  obtain ⟨g,hg,hr',ht⟩ := H _ hs
  rwa [rapid_ext hf hr' ((read (Meridian.mem hf)).unique ht)]

lemma span_rank (D : Realization v Y h m) (hd : Meridian.Regular D.prob)
    (hc : CCount v Y h m (Icc (-a) a) p) :
    FiniteDimensional ℝ (MeridianSpan v Y h m a) ∧
      finrank ℝ (MeridianSpan v Y h m a) ≤ 2*p := by
  obtain ⟨R⟩ := Meridian.resolve D.prob
  choose e he hu using D.entry R hd
  have hh := D.count R (I := Icc (-a) a) bddAbove_Icc he (orth_fields R.basis hu)
  have hm := hc.unique hh
  let J := R.val ⁻¹' Icc (-a) a
  let e' (i : J) := e i
  let _ : Fintype J := (R.finite (I := Icc (-a) a) bddAbove_Icc).fintype
  have hs : MeridianSpan v Y h m a ≤ Submodule.span ℂ (range e') := by
    apply Submodule.span_le.mpr
    rintro f ⟨b,hb,hf⟩
    have hx := R.finite_span (I := Icc (-a) a) bddAbove_Icc
      ((D.classical hf.1).mp hf).2 (abs_le.mp hb)
    rw [J_lift] at hx
    exact representatives (fun i : J => R.basis i) e' (fun i => hu i) hf.1 hx fun i => (he i).1
  have : FiniteDimensional ℂ (Submodule.span ℂ (range e')) := FiniteDimensional.span_of_finite ℂ (Set.finite_range e')
  have : FiniteDimensional ℂ (MeridianSpan v Y h m a) := Submodule.finiteDimensional_of_le hs
  have : FiniteDimensional ℝ (MeridianSpan v Y h m a) := Module.Finite.trans ℂ (MeridianSpan v Y h m a)
  refine ⟨inferInstance,?_⟩
  rw [← finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex]
  apply Nat.mul_le_mul_left
  refine (Submodule.finrank_mono hs).trans ?_
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card,hm,← Set.fintypeCard_eq_ncard]
  exact Fintype.card_range_le e'

end Corner.BandRank
