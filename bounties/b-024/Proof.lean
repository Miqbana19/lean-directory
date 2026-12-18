import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  have hrange : s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true := by
    unfold RegionTable.containsWritable at writable
    unfold RegionTable.containsRange
    rw [List.any_eq_true] at writable ⊢
    obtain ⟨r, hr, hrr⟩ := writable
    exact ⟨r, hr, by simp_all⟩
  have hround : readByWidth (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
        (s.regs.get src % 2 ^ (w.bytes * 8)) w) (effectiveAddr (s.regs.get dst) off) w
      = s.regs.get src % 2 ^ (w.bytes * 8) := by
    cases w
    · simp only [Width.bytes, readByWidth, writeByWidth]
      exact readU8_writeU8_same _ _ _ (Nat.mod_lt _ (by decide))
    · simp only [Width.bytes, readByWidth, writeByWidth]
      unfold readU16
      show (writeU16 s.mem _ _).read _ % 256 + (writeU16 s.mem _ _).read (_ + 1) % 256 * 0x100 = _
      rw [writeU16_read_at_0, writeU16_read_at_1]
      omega
    · simp only [Width.bytes, readByWidth, writeByWidth]
      exact readU32_writeU32_same _ _ _ (Nat.mod_lt _ (by decide))
    · simp only [Width.bytes, readByWidth, writeByWidth]
      exact readU64_writeU64_same _ _ _ (Nat.mod_lt _ (by decide))
  have h1 : step (.stx w dst off src) s =
      { s with mem := (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w), pc := s.pc + 1 } := by
    unfold step
    simp only [writable, ↓reduceIte]
  rw [h1]
  have h2 : step (.ldx w dst' src' off')
        { s with mem := (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w), pc := s.pc + 1 } =
      { s with regs := (s.regs.set dst' (s.regs.get src % 2 ^ (w.bytes * 8))), mem := (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off) (s.regs.get src % 2 ^ (w.bytes * 8)) w), pc := (s.pc + 1 + 1) } := by
    unfold step
    simp only [sameAddr, hrange, ↓reduceIte, hround]
  rw [h2]
  exact RegFile.get_set_self _ _ _ notFp
